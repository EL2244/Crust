import MoulinMajority.Sealed.Identify.Proof.SeatRest
import MoulinMajority.Sealed.Identify.Proof.SeatSalts
/-! # The walk along the life of the coordinator -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open MoulinMajority.Packed
variable {L : Split.Trace G}
theorem Both.then {o : Table G} {p : Coordinator D α} {f : α → Coordinator D β} {P : α → Held G → St D → Prop} {Q : β → Held G → St D → Split.Trace G → Prop}
    (u : Gives o p m z P) (v : Still p) (k : ∀ a m' z', P a m' z' → m'.salts = m.salts → Both o (f a) m' z' L Q) : Both o (p >>= f) m z L Q :=
  Both.bind ((Both.of u (v m L)).mono fun a m' z' _ ⟨x, y, e⟩ => e ▸ k a m' z' x y)
theorem Both.modify {o : Table G} {g : Held G → Held G} {f : PUnit → Coordinator D β} {Q : β → Held G → St D → Split.Trace G → Prop} (u : Both o (f ⟨⟩) (g m) z L Q) :
    Both o (_root_.modify g >>= f) m z L Q := u
theorem Both.point {o : Table G} {x : Point G} {f : x.Ans → Coordinator D β} {Q : β → Held G → St D → Split.Trace G → Prop} (u : Both o (f (o (.inr x))) m z L Q) :
    Both o (Identify.point x >>= f) m z L Q := u
/-- The processes of the entry are not among those of P. -/
def Off (P : Party G → ℕ → Prop) : Outcome G → Prop | .load .. => True | .phase t c .. => ∀ j ∈ t.signers \ G.corrupt, ¬ P j (c j)
def Old (P : Party G → ℕ → Prop) (z : St D) : Prop := ∀ x : Party G × ℕ, P x.1 x.2 → Deep x.1 x.2 z
theorem old_steady {g : Table G} {P} : Steady g (Old (D := D) P) := Steady.all (s := fun x : Party G × ℕ => P x.1 x.2) fun _ _ => deep_steady
theorem batch_placed (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {key K i n P} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (b : Base w z) (cz : Unended z) (old : Old P z) (cnt : Counted m L) :
    Both w.o (batchKept (D := D) dec w.pub.1 S i key K n) m z L fun y m' z' L' => Clashed w m' ∨ ∃ rid salt,
      (∀ x ∈ y.2, Placed w z' L' (x, L.length, rid, salt) ∧ Off P x) ∧ y.2.Pairwise fun x x' => Parted (x, L.length, rid, salt) (x', L.length, rid, salt) := by
  have none' {y m' z' L'} : Clashed w m' ∨ ∃ rid salt, (∀ x ∈ ((y, []) : (Option (Finding G) × Bool) × List (Outcome G)).2, Placed w z' L' (x, L.length, rid, salt) ∧ Off P x) ∧
      ((y, []) : (Option (Finding G) × Bool) × List (Outcome G)).2.Pairwise fun x x' => Parted (x, L.length, rid, salt) (x', L.length, rid, salt) := .inr ⟨0, 0, nofun, .nil⟩
  have st := (base_steady (w := w)).and ((calm_steady (o := w.o)).and (old_steady (P := P)))
  rw [batchKept]
  refine Both.then (P := fun _ m' z' => m' = m ∧ Base w z' ∧ Unended z' ∧ Old P z') (Gives.hear fun a z₁ fr => ⟨rfl, st.2 _ _ (st.free fr ⟨b, cz, old⟩)⟩) (still_hear rfl) ?_
  rintro a _ z₁ ⟨rfl, b₁, c₁, o₁⟩ -
  refine Both.modify (Both.then (((start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl b₁ fun j hj =>
    List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)).both calm_steady c₁ fun _ _ _ u v => And.intro u v)) (still_gather rfl)
    fun x m₂ z₂ ⟨c₂, b₂, le, eqm, tr, _, said⟩ s₂ => ?_)
  dsimp only
  split
  · exact Both.pure none'
  rename_i none
  have new (j) (hj : j ∈ (Task.batch S.toFinset key K).parties \ G.corrupt) := (said j hj).resolve_left fun e => (sorted_none none (mem_sdiff.1 hj).1).1 e.1
  have sub {j} (hj : j ∈ (Task.batch S.toFinset key K).signers \ G.corrupt) : j ∈ (Task.batch S.toFinset key K).parties \ G.corrupt :=
    sdiff_subset_sdiff signers_sub (Subset.refl _) hj
  have kept : key ∈ w.pub.1 := by
    obtain ⟨j, hj, hc⟩ := some_honest hG ok
    obtain ⟨u, -, -, adm, -⟩ := new j (mem_sdiff.2 ⟨hj, hc⟩)
    exact kept_of_admits b adm
  have off (j) (hj : j ∈ (Task.batch S.toFinset key K).signers \ G.corrupt) : ¬ P j (a.proc j) := fun u => by
    obtain ⟨_, -, e, -⟩ := new j (sub hj)
    obtain ⟨_, e', -⟩ := o₁ (j, a.proc j) u
    cases e.symm.trans e'
  have born : ∀ j ∈ (Task.batch S.toFinset key K).signers \ G.corrupt, Born j (a.proc j) z₂ := fun j hj =>
    let ⟨_, _, _, _, e⟩ := new j (sub hj); ⟨_, e, .inl ⟨rfl, rfl⟩⟩
  have st' := (base_steady (w := w)).and ((calm_steady (o := w.o)).and
    (Steady.all (s := (· ∈ (Task.batch S.toFinset key K).signers \ G.corrupt)) fun j _ => born_steady (j := j) (p := a.proc j)))
  refine Both.point (Both.point (Both.point (Both.bind ?_)))
  refine (Both.of ((early_rule hG ⟨ok, _, _, _, rfl⟩ reads key hi _ _ ⟨a.source, _, 0⟩ _ m₂ z₂ b₂ (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm)
    (.inl ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩)).both st' ⟨b₂, c₂, born⟩ fun _ _ _ u v => And.intro u v) (early_salt _ _ rfl (cnt.same s₂))).mono
    fun y m₃ z₃ L₃ ⟨⟨b₃, u⟩, salt⟩ => ?_
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · obtain ⟨u, e, -, adm, p⟩ := new j hj
    refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
    simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with f | ⟨κ, h', x'⟩
  · exact Both.pure none'
  rcases u with u | ⟨-, e', tied, valid, done, len⟩
  · exact (Both.of (clashed_kept (Q := fun _ _ _ => False) (rest_eq (t := .batch S.toFinset key K) (h := h') (dec := dec) (c := a.proc) (pub := w.pub.1) (i := i) (key := key)
      (n := n) (κ := κ) (x := x')) spares_rest b₃.1 u) (still_restKept m₃ L₃)).mono fun _ _ _ _ v => .inl (v.1.resolve_right id)
  · refine (Both.of (rest_placed hG rfl ok kept reads hi b₃.1 b₃.2.1 b₃.2.2 tied valid done len ((salt.2.2 _ _ _ rfl).2 tied.two).2) (still_restKept m₃ L₃)).mono
      fun _ _ _ _ ⟨v, _, e⟩ => v.imp_right fun ⟨all, pair⟩ => ⟨_, _, fun x hx => ⟨e ▸ (all x hx).1, ?_⟩, pair⟩
    have := (all x hx).2
    cases x with
    | load => trivial
    | phase => obtain ⟨rfl, rfl⟩ := this; exact off
/-- A batch with no room for a phase logs none. -/
theorem batch_short {o : Table G} {pub S i key K n} : Gives o (batchKept (D := D) dec pub S i key K n) m z fun y _ _ => ∀ e ∈ y.2, Phased e → 0 < n := by
  rcases n with _ | n
  swap; · exact (show Gives o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ _ _ _ => Nat.succ_pos _
  rw [batchKept]
  refine Gives.all fun a m z => Gives.all fun _ m z => Gives.all fun x m z => ?_
  dsimp only
  split
  · exact Gives.pure nofun
  refine Gives.all fun _ m z => Gives.all fun _ m z => Gives.all fun _ m z => Gives.all fun y m z => ?_
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure nofun
  refine Gives.all fun y m z => ?_
  rcases y with y | ⟨_ | p, h''⟩
  · exact Gives.pure nofun
  · exact Gives.pure fun _ u => by cases List.mem_singleton.1 u; exact nofun
  · exact Gives.bind (Gives.pure (Gives.pure fun _ u => by cases List.mem_singleton.1 u; exact nofun))
/-- The process p of party j serves the entry. -/
def Serves (j : Party G) (p : ℕ) : Outcome G → Prop | .load .. => False | .phase t c .. => j ∈ t.signers \ G.corrupt ∧ p = c j
theorem life_placed (hG : G.Ok) (reads : Reads D dec) {key : KeyInfo} {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G} {P} (hz : Base w z) (cz : Unended z)
    (old : Old P z) (cnt : Counted m L) (hp : Two p) : Both w.o (lifetimeKept (D := D) dec w.pub.1 key k n p) m z L fun y m' z' L' => Clashed w m' ∨
      ∃ l : List (Label G), l.map (·.1) = y.2 ∧ (∀ x ∈ l, Placed w z' L' x ∧ Off P x.1 ∧ L.length ≤ x.2.1 ∧ (Phased x.1 → x.2.1 + 1 < L.length + n)) ∧ l.Pairwise Parted := by
  induction n generalizing p z m L P with
  | zero => exact Both.pure (.inr ⟨[], rfl, nofun, .nil⟩)
  | succ n ih =>
    have st := (base_steady (w := w)).and ((calm_steady (o := w.o)).and (old_steady (P := P)))
    rw [lifetimeKept]
    refine Both.then (P := fun _ m' z' => m' = m ∧ Base w z' ∧ Unended z' ∧ Old P z') (Gives.hear fun a z₁ fr => ⟨rfl, st.2 _ _ (st.free fr ⟨hz, cz, old⟩)⟩) (still_hear rfl) ?_
    rintro a m z₁ ⟨rfl, h₁, c₁, o₁⟩ -
    split
    swap
    · exact Both.pure (.inr ⟨[], rfl, nofun, .nil⟩)
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -, -, hon⟩ := Bound.pick_prefix e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
      ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Bound.widen_task e2 ok
    generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep ⊢
    have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
      rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    refine Both.bind ((((batch_placed hG reads okw hi h₁ c₁ o₁ cnt).and Both.grows).and (Both.of (((Gives.unmap batch_eq (batch_rule hG reads okw hi h₁)).both st ⟨h₁, c₁, o₁⟩
      fun _ _ _ u v => And.intro u v).and batch_short) (counted_batch cnt))).mono fun ⟨⟨y, b⟩, l⟩ m₂ z₂ L₂ ⟨⟨u, sub⟩, ⟨⟨h₂, h⟩, short⟩, cnt₂, grew⟩ => Both.bind ?_)
    have clash (cl : Clashed w m₂) {q} : Both w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ L₂ fun _ m' _ _ => Clashed w m' :=
      (Both.of (clashed_kept (Q := fun _ _ _ => False) (lifetime_eq _ _) spares_lifetime h₂.1 cl) (counted_life n cnt₂)).mono fun _ _ _ _ a => a.1.resolve_right id
    rcases u with cl | ⟨rid, salt, all, pair⟩
    · exact (clash cl).mono fun _ _ _ _ a => Both.pure (.inl a)
    rcases h with cl | ⟨-, h⟩
    · exact (clash cl).mono fun _ _ _ _ a => Both.pure (.inl a)
    have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
    have le : L.length ≤ L₂.length := by
      have nd : L.Nodup := (List.Nodup.of_map _ (cnt.2 ▸ List.nodup_reverse.2 List.nodup_range))
      exact (List.subperm_of_subset nd sub).length_le
    let l₁ : List (Label G) := l.map (·, L.length, rid, salt)
    have now : ∀ x ∈ l₁, Placed w z₂ L₂ x := fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact (all e he).1
    have go {q} (two : Two q) : Both w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ L₂ fun y m' z' L' => Clashed w m' ∨
        ∃ l' : List (Label G), l'.map (·.1) = l ++ y.2 ∧ (∀ x ∈ l', Placed w z' L' x ∧ Off P x.1 ∧ L.length ≤ x.2.1 ∧ (Phased x.1 → x.2.1 + 1 < L.length + (n + 1))) ∧ l'.Pairwise Parted := by
      refine (((ih (P := fun j p => P j p ∨ ∃ e ∈ l, Serves j p e) h₂.1 h₂.2.1 (fun x hx => hx.elim (h₂.2.2 x) fun ⟨e, he, s⟩ => ?_) cnt₂ two).and Both.grows).and
        (Both.of ((show Gives w.o _ m₂ z₂ fun _ _ _ => True from Wp.trivial).both (all_steady l₁) now fun _ _ _ u _ => u) (counted_life n cnt₂))).mono
        fun y m' z' L' ⟨⟨v, sub'⟩, still, _⟩ => v.imp_right fun ⟨l₂, e₂, all₂, pair₂⟩ => ⟨l₁ ++ l₂, by simp [l₁, e₂, Function.comp_def], fun x hx => ?_,
          List.pairwise_append.2 ⟨List.pairwise_map.2 pair, pair₂, fun x hx x' hx' => ?_⟩⟩
      · have := (all e he).1
        cases e with
        | load => exact s.elim
        | phase =>
          obtain ⟨-, -, -, -, -, _, _, _, _, -, -, u⟩ := this
          obtain ⟨-, a, ha, ⟨-, -, -, -, b, hb, -⟩, -⟩ := u _ s.1
          exact ⟨a, s.2 ▸ ha, deep_iff.2 (by rw [Option.mem_def.1 hb]; rfl)⟩
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
          exact ⟨(still _ hx).mono sub', (all e he).2, le_rfl, fun u => by have := short e he u; dsimp only; omega⟩
        refine ⟨(all₂ x hx).1, ?_, le.trans (all₂ x hx).2.2.1, fun u => by have := (all₂ x hx).2.2.2 u; omega⟩
        have := (all₂ x hx).2.1
        rcases x with ⟨_ | _, _⟩
        exacts [trivial, fun j hj u => this j hj (.inl u)]
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        have pl := (all e he).1
        obtain ⟨-, off, big, -⟩ := all₂ x' hx'
        rcases x' with ⟨_ | _, no, _⟩ <;> cases e <;> try trivial
        obtain ⟨-, -, -, ⟨s, ms, en, -⟩, -⟩ := pl
        refine .inr ⟨fun z => ?_, fun j hj z => off j (sdiff_subset_sdiff inter_subset_right (Subset.refl _) hj)
          (.inr ⟨_, he, sdiff_subset_sdiff inter_subset_left (Subset.refl _) hj, z.symm⟩)⟩
        have : s.1.h.no ∈ (List.range L₂.length).reverse := cnt₂.2 ▸ List.mem_map_of_mem ms
        simp only [List.mem_reverse, List.mem_range] at this
        dsimp only at big; omega
    rcases y with _ | y
    · exact (go (q := p.after key.committee a.search b) two).mono fun _ _ _ _ a => Both.pure a
    refine (go (q := (p.after key.committee a.search b).note key.committee (i :: W) y) fun e he => ?_).mono fun _ _ _ _ a => Both.pure a
    rw [(note_fields _ _ _ _).2.1] at he
    refine (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => ?_
    rcases h y rfl with h' | ⟨-, h'⟩
    · exact (h'.2.1 e u).1
    · rw [h'] at u; cases u
theorem whole_seated (hG : G.Ok) (reads : Reads D dec) (n : ℕ) (b : Base w (first' w)) : Both w.o (whole' (D := D) dec w.pub.1 n) {} (first' w) []
    fun y m z L => Base w z ∧ (Clashed w m ∨ (∀ e ∈ y.2.2, Right w z e) ∧ Seated w z L n y.2.2) := by
  have st := (base_steady (w := w)).and (calm_steady (o := w.o))
  refine Both.then (P := fun _ m' z' => m' = {} ∧ Base w z' ∧ Unended z') (Gives.hear fun a z₁ fr => ⟨rfl, st.2 _ _ (st.free fr ⟨b, fun _ _ _ u => by cases u⟩)⟩) (still_hear rfl) ?_
  rintro a _ z ⟨rfl, b₁, c₁⟩ -
  have hk : let k := if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4; 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k := by
    dsimp only; split_ifs with e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
    · omega
  have cnt : Counted ({} : Held G) [] := ⟨rfl, rfl⟩
  refine Both.bind (((life_placed (P := fun _ _ => False) (p := {}) hG reads hk n b₁ c₁ nofun cnt nofun).and
    (Both.of ((life_true (p := {}) hG reads hk n b₁ nofun).both base_steady b₁ fun _ _ _ u v => And.intro u v) (counted_life n cnt))).mono
    fun y m' z' L' ⟨u, ⟨b', v⟩, c', len⟩ => Both.pure ⟨b', ?_⟩)
  rcases u with u | ⟨l, e, all, pair⟩
  · exact .inl u
  exact v.imp_right fun v => ⟨v, c'.2, by simpa using len, l, e, fun x hx => (all x hx).1, pair, fun x hx u => by simpa using (all x hx).2.2.2 u⟩
end MoulinMajority.Sealed.Identify.Sure
