import Rime.Proof.Costs.Tool
import Rime.Proof.Lists.Keep
open Common.Hop
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} {Q α β : Type} {R : Q → Type} {G : Setting}
theorem settles_of {c : Q → Bool} {room : Room} {b w k n : ℕ} {p : Prog Q R β} {rank : β → ℕ} {notes : β → List (Note G)}
    (h : Law.Calls c p n) (l : Leaves (fun y => offers (notes y) ≤ room.offer.toNat ∧ commits (notes y) ≤ room.commit.toNat ∧
      (room.offer.toNat - offers (notes y)) * b + (room.commit.toNat - commits (notes y)) * (3 * w) + rank y * w + n ≤
        room.offer.toNat * b + room.commit.toNat * (3 * w) + k * w) p)
    (e : n ≤ room.offer.toNat * b + room.commit.toNat * (3 * w) + k * w) : Settles c room b w k p rank notes := fun m => by
  have u {P : β → Prop} {P' : β → ℕ → Prop} {N : ℕ} (l : Leaves P p) (e : n ≤ N) (i : ∀ y r, P y → N - n ≤ r → P' y r) :
      Law.Spends c p N P' := by
    clear * - h l e i
    induction p generalizing n N with
    | ret a => exact i _ _ l (Nat.sub_le ..)
    | draw q f ih => exact fun a ha => ih a (h a ha) (l a) e i
    | ask x f ih =>
      exact ⟨h.1.trans e, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right e _) fun y j a z => i y j a (by have := h.1; omega)⟩
  exact u l (by omega) fun y r a z => ⟨a.1, a.2.1, by have := a.2.2; omega⟩
def Busy (room : Room) (k o c r : ℕ) : Prop :=
  (room.offer ∧ room.commit ∧ c = 1 ∧ (o = 1 ∧ r ≤ 2 ∨ o = 0 ∧ r = k)) ∨ (o = 0 ∧ c = 0 ∧ r + 1 ≤ k)
theorem settles_busy_here {c : Q → Bool} {room : Room} {b w k : ℕ} {p : Prog Q R β} {rank : β → ℕ} {notes : β → List (Note G)}
    (h : Law.Calls c p w) (l : Leaves (fun y => Busy room k (offers (notes y)) (commits (notes y)) (rank y)) p)
    (e : room.commit ∨ 1 ≤ k) : Settles c room b w k p rank notes := by
  refine settles_of h (leaves_mono l fun y a => ?_) ?_
  · rcases a with ⟨a₁, a₂, a₃, ⟨a₄, a₅⟩ | ⟨a₄, a₅⟩⟩ | ⟨a₁, a₂, a₃⟩
    · have := Nat.mul_le_mul_right w a₅; simp only [a₁, a₂, a₃, a₄, Bool.toNat_true]; omega
    · simp only [a₁, a₂, a₃, a₄, a₅, Bool.toNat_true]; omega
    · have := Nat.mul_le_mul_right w a₃; rw [Nat.add_mul] at this; simp only [a₁, a₂, Nat.sub_zero]; omega
  · rcases e with e | e
    · simp only [e, Bool.toNat_true]; omega
    · have := Nat.mul_le_mul_right w e; omega
theorem settles_idle_here {c : Q → Bool} {room : Room} {b w k : ℕ} {p : Prog Q R β} {rank : β → ℕ} {notes : β → List (Note G)}
    (h : Law.Calls c p 0) (l : Leaves (fun y => notes y = [] ∧ rank y = k) p) : Settles c room b w k p rank notes :=
  settles_of h (leaves_mono l fun y a => by simp [a.1, a.2, offers, commits]) (Nat.zero_le _)
theorem settles_offer_here {c : Q → Bool} {room : Room} {w k : ℕ} {p : Prog Q R β} {rank : β → ℕ} {notes : β → List (Note G)}
    (h : Law.Calls c p 1) (l : Leaves (fun y => notes y = [.offer] ∧ rank y = k) p) (e : room.offer) : Settles c room 1 w k p rank notes :=
  settles_of h (leaves_mono l fun y a => by simp [a.1, a.2, offers, commits, e]) (by simp only [e, Bool.toNat_true]; omega)
variable (C' : PieceSet (setting ℓ W))
theorem use_kinds (m : Sim ℓ W R) (g a room) (x : Req ℓ W) (s : Sess.Link ℓ W) (hx : x ≠ .offer ∧ ∀ u salt S, x ≠ .commit u salt S) :
    Sess.step m C' g a room x s = pure ((none, s, []), false) ∨ 1 ≤ rankOf s.other ∧ Post (fun _ => True) (Sess.step m C' g a room x s)
      fun r _ => Busy room (rankOf s.other) (offers r.1.2.2) (commits r.1.2.2) (rankOf r.1.2.1.other) := by
  obtain ⟨so, st⟩ := s
  cases x with
  | offer => exact absurd rfl hx.1
  | commit u salt S => exact absurd rfl (hx.2 u salt S)
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact .inl rfl; skip; exact .inl rfl]
    by_cases t : k.o.u = u ∧ ctx.length < 256 <;> [skip; exact .inl (if_neg t)]
    refine .inr ⟨one_le_two, ?_⟩
    have z : ∀ {r}, r ≤ 1 → Busy room 2 0 0 r := fun h => .inr ⟨rfl, rfl, by omega⟩
    refine Post.ite (fun _ => Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun mu => Post.bind (Lists.post_any _ _) fun ct =>
      Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun sig => ?_) fun _ => Post.pure fun _ _ => z zero_le_one)
      fun _ => Post.pure fun _ _ => z zero_le_one) fun h => absurd t h
    rcases sig with _ | sig
    · exact Post.pure fun _ _ => z zero_le_one
    refine Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun r => ?_) fun _ => Post.bind (Lists.post_any _ _) fun r => ?_ <;>
      rcases r with _ | k'
    · exact Post.pure fun _ _ => z zero_le_one
    · exact Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => z le_rfl
    · exact Post.pure fun _ _ => z zero_le_one
    · exact Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => z le_rfl
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c⟩ <;> [exact .inl rfl; exact .inl rfl; skip]
    by_cases t : k.o.u = u <;> [skip; exact .inl (if_neg t)]
    have z : Busy room 1 0 0 0 := .inr ⟨rfl, rfl, le_rfl⟩
    exact .inr ⟨le_rfl, Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun o => Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun _ =>
      Post.bind (Lists.post_any _ _) fun _ => Post.bind (Lists.post_any _ _) fun _ => Post.ite
        (fun _ => Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => z) fun _ => Post.pure fun _ _ => z)
      fun _ => Post.pure fun _ _ => z) fun h => absurd t h⟩
abbrev marks (ℓ : Line) (W : World ℓ.n) : Tries.Call ℓ ⊕ Sess.Own ℓ W → Bool := every Tries.Call.isOra
theorem priced : (caller (ℓ := ℓ) (W := W)).Priced (marks ℓ W) (1 + 1) 1 0 0 0 (ℓ.n * 1 + 0) :=
  caller_costs (fun _ => le_rfl) (fun _ => le_rfl) fun _ hx => (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le
theorem offer_one (g a) : Cost (marks ℓ W) (Sess.offer caller g a) 1 :=
  ((priced.seeds _ _).bind fun _ => (Cost.number _).bind fun _ => (Cost.each fun _ => (priced.close _ _ _).bind fun _ =>
    (priced.close _ _ _).bind (n' := 0) fun _ => Cost.pure _).bind fun _ => Cost.bind (n := 1) (n' := 0)
      (fun _ => Law.calls_map.2 (calls_one _)) fun _ => Cost.pure _).mono (by simp)
theorem step_settles (g a room x) (s : Sess.Link ℓ W) (K) : Settles (marks ℓ W) room 1 (work ℓ) (rankOf s.other)
    (Sess.step caller C' g a room x s K) (rankOf ·.1.1.2.1.other) (·.1.1.2.2) := by
  have hw := priced.step C' (w := work ℓ) g a room x s (by unfold work; omega) (by unfold work; omega) (by unfold work; omega) K
  have other (hx : x ≠ .offer ∧ ∀ u salt S, x ≠ .commit u salt S) : Settles (marks ℓ W) room 1 (work ℓ) (rankOf s.other)
      (Sess.step caller C' g a room x s K) (rankOf ·.1.1.2.1.other) (·.1.1.2.2) := by
    rcases use_kinds C' caller g a room x s hx with e | ⟨e, l⟩
    · rw [e]; exact settles_idle_here trivial ⟨rfl, rfl⟩
    · exact settles_busy_here hw (l K trivial) (.inr e)
  obtain ⟨so, st⟩ := s
  cases x with
  | offer =>
    simp only [Sess.step, run_ite]; split
    · rename_i h
      exact settles_offer_here (calls_add (m := 0) (offer_one g a K) fun _ => trivial) (leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩) h.2
    · exact settles_idle_here trivial ⟨rfl, rfl⟩
  | commit u salt S =>
    rcases so with _ | o
    · exact settles_idle_here trivial ⟨rfl, rfl⟩
    by_cases t : o.u = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit
    · suffices l : Post (fun _ => True) (Sess.step caller C' g a room (.commit u salt S) ⟨some o, st⟩) fun r _ =>
          Busy room (rankOf st) (offers r.1.2.2) (commits r.1.2.2) (rankOf r.1.2.1.other) from settles_busy_here hw (l K trivial) (.inl t.2.2.2)
      refine Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun r => ?_) fun h => absurd t h
      rcases r with _ | k
      · exact Post.pure fun _ _ => .inl ⟨t.2.2.1, t.2.2.2, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => .inl ⟨t.2.2.1, t.2.2.2, rfl, .inl ⟨rfl, le_rfl⟩⟩
    · rw [show Sess.step caller C' g a room (.commit u salt S) ⟨some o, st⟩ = pure ((none, ⟨some o, st⟩, []), false) from if_neg t]
      exact settles_idle_here trivial ⟨rfl, rfl⟩
  | reveal => exact other ⟨nofun, nofun⟩
  | sign => exact other ⟨nofun, nofun⟩
abbrev rank (l : Sess.Link ℓ W) : ℕ := rankOf l.other
theorem quiet (x) (hx : ¬ isOra x) (hr : ∀ i l f y, x ≠ .request i l f y) (s : Sess.State ℓ W) :
    Law.Calls (marks ℓ W) (Sess.answer caller C' x s) 0 ∧ Leaves (fun r => r.2.log = s.log ∧ r.2.links = s.links) (Sess.answer caller C' x s) := by
  cases x with
  | s x => exact absurd rfl hx
  | f y => exact absurd rfl hx
  | tries =>
    simp only [Sess.answer]; split
    exacts [⟨Law.calls_map.2 priced.tries, leaves_map _ fun _ => ⟨rfl, rfl⟩⟩, ⟨trivial, rfl, rfl⟩]
  | deal img =>
    simp only [Sess.answer]; split
    exacts [⟨Law.calls_map.2 (priced.deal ..), leaves_map _ fun _ => ⟨rfl, rfl⟩⟩, ⟨trivial, rfl, rfl⟩]
  | load i E k =>
    simp only [Sess.answer]; split <;> [skip; exact ⟨trivial, rfl, rfl⟩]
    refine ⟨calls_ite (calls_ite (calls_le (m := 0) (calls_mapM fun _ => Law.calls_map.2 (priced.check ..)) (fun _ => trivial)
      (by simp)) trivial) trivial, ?_⟩
    split_ifs <;> first
      | exact ⟨rfl, rfl⟩
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_
         show Sess.State.log (Prod.snd (ite _ _ _)) = _ ∧ Sess.State.links (Prod.snd (ite _ _ _)) = _; split <;> exact ⟨rfl, rfl⟩)
  | name gid vs =>
    refine ⟨trivial, ?_⟩
    show Sess.State.log _ = _ ∧ Sess.State.links _ = _; simp only; split <;> [skip; exact ⟨rfl, rfl⟩]
    split <;> exact ⟨rfl, rfl⟩
  | request i l free x => exact absurd rfl (hr _ _ _ _)
theorem spends_kept {c : Q → Bool} {p : Prog Q R β} {P : β → Prop} {P' : β → ℕ → Prop} {n : ℕ} (h : Law.Calls c p 0) (l : Leaves P p)
    (i : ∀ y r, P y → n ≤ r → P' y r) : Law.Spends c p n P' :=
  Pass.spends_up (spends_of h l) (Nat.zero_le n) fun y _ _ a e => i y _ a (by omega)
theorem early_free : Free (toTries C') Dealt.Call.isOra (every Tries.Call.isOra) (W.qOff + 3 * work ℓ * W.qC) := by
  refine ⟨fun s => Few rank s.links, fun s => purse (G := setting ℓ W) 1 (work ℓ) rank s.log s.links, fun i => ?_, fun x s m hx h => ?_,
    fun _ _ _ => trivial⟩
  · exact Law.spends_map.2 fun _ _ => ⟨(few_start rfl).1,
      (purse_start (G := setting ℓ W) (b := 1) (rank := rank) (v := ⟨none, none⟩) rfl).le.trans (by rw [Nat.one_mul])⟩
  · by_cases hr : ∀ i l f y, x ≠ .request i l f y
    · exact spends_kept (quiet C' x hx hr s).1 (quiet C' x hx hr s).2 fun y r e l => by
        rw [e.1, e.2]; exact ⟨h, l⟩
    · simp only [ne_eq, not_forall, not_not] at hr; obtain ⟨i, l, f, y, rfl⟩ := hr
      refine (?_ : Law.Spends (marks ℓ W) (Sess.answer caller C' (.request i l f y) s) _ fun y r => Few rank y.2.links ∧
        purse (G := setting ℓ W) 1 (work ℓ) rank y.2.log y.2.links + m ≤ r)
      simp only [Sess.answer]; split
      · rename_i g E _ _
        exact Law.spends_map.2 ((settle (G := setting ℓ W) (log := s.log) (gid := g.gid) (free := f) (k := (i, l)) (i := i) h m
          (step_settles C' g ⟨i, s.ks i, E⟩ _ y _ s.kept)).imp fun y r e => by dsimp only; convert e)
      · exact ⟨h, le_rfl⟩
end Rime.Costs
