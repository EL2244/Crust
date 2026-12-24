import Graupel.Witness.Resharing.Local
import Graupel.Witness.Resharing.Run
/-! # Graupel across resharing: a move to a committee with corrupt members

The adversary runs the corrupt participants itself, by the honest code, and the honest participants end the move. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings Model.game

variable {k : Rings L kem} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {S : Finset Party} {r : L.Place}
theorem does_startL (h : FairL C S r) (b : Number) (m : In (request F κ.table S r) b) :
    Does g ((start F C k κ a).state ((request F κ.table S r).seat b)) (.inl (order F κ.table S r)) fun z => ∃ u,
      let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩
      z.1 = .inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1)) ∧
      s.At z.2 b (.greeted (s.role b) s.tid (s.nonce b)) fun ρ => Lasts (s.ring b) ρ ∧
        ∀ c, s.q.Keyed b c → ρ.sent 0 c = some (s.sent b c) := by
  let q := request F κ.table S r
  let c := cores (E := E) F k.1 κ.table (shares κ a) (q.seat b)
  have act : action (CT := kem.CT) c (.inl (order F κ.table S r)) = some (.start q) := by
    have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
    simp only [action, order, z]
    exact if_pos ⟨rfl, trivial⟩
  have role : c.role q = some b := by
    rcases m with m | m
    · have e : q.seat b = (0, b.party) := Prod.ext (if_pos m.1) rfl
      exact (if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, e, if_true]; rfl⟩).trans (congrArg some (old_party m.1))
    · have e : q.seat b = (r, b.party) := Prod.ext (if_neg m.1.not_gt) rfl
      have ne : (q.seat b).1 ≠ 0 := e ▸ h.later.ne'
      exact (if_neg fun u => ne u.1).trans ((if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, if_neg ne]; rfl⟩).trans
        (congrArg some (new_party m.1)))
  show Acts F g k.1 b.party (c.step 0 _) _ _
  simp only [Core.step, act]
  rw [if_pos ⟨fun j m => (h.old j m).1, h.many, h.later⟩, role]
  exact Acts.next (acts_greet q b) fun y ⟨u, e, l⟩ =>
    ⟨u, congrArg Sum.inr (congrArg Prod.fst e), y.2, congrArg (·, y.2, k.1) (congrArg Prod.snd e), l⟩
section
variable {ek : Seat L → kem.EK} {i : Party} {ρ : Ring kem} {c : Core E L} {rr : ℕ} {o : Role L} {rid view : Digest}
/-- Round 7 stores the share, and the store keeps the stored pair keys. -/
theorem acts_storeFull {l x v} (h : c.runs rr = .listed o rid view x v) (ok : On (·.val < L.n o.q.new) l ∧ l o.me.party = some v ∧
      Passes (L.t o.q.new) (L.n o.q.new) (fun k => (l k).getD 0) ∧ c.held.isNone) :
    Acts F g ek i (advance c rr (.lists l)) ρ fun y => (∃ t, y.1.1 = .stored t) ∧ y.1.2 = { c.put rr .idle with
      held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, c.table, F.hash (.inr (.group c.table.toPublished (L.t o.q.new)
        (L.n o.q.new) (F.hash (.inr (.handle view l))))), x, 0⟩, fun _ => .idle, fun _ => none⟩ } ∧
      ∀ j, j ≠ i → y.2.held j = F.prf (ρ.made rr (newNo j)) (.stored rid (min i j) (max i j)) := by
  simp only [advance, h]
  rw [if_pos ok]
  exact (gets_hash _).next (Acts.next (P := fun y => ∀ j, j ≠ i → y.2.held j = F.prf (ρ.made rr (newNo j))
    (.stored rid (min i j) (max i j))) (fun j ne => if_neg ne) fun y u =>
      (gets_hash _).next (gets_tags.last ⟨⟨_, rfl⟩, rfl, u⟩))
end
variable (g C) in
/-- The state after the run, at honest machines. -/
structure EndedL (s : Scene F) (change : Party → Values) (w : Conf F) : Prop where
  started : ∀ b, In s.q b → s.q.seat b ∉ C → w.log.Started (s.q.seat b) 0 (order F s.κ.table s.S s.r)
  old : ∀ j : Party, (0, j) ∉ C → share F w (0, j) = some (shares s.κ s.a j)
  out : ∀ i : Party, L.n s.r ≤ i.val → (s.r, i) ∉ C → share F w (s.r, i) = none
  new : ∀ i : Party, i.val < L.n s.r → (s.r, i) ∉ C → let l := marked (·.val < L.n s.r) fun j => s.list g (point j) + change j
    if l i = some (s.list g (point i)) ∧ Passes (L.t s.r) (L.n s.r) fun j => (l j).getD 0 then
      w.log.Noted (s.r, i) 0 (.key s.κ.table.pk) ∧ share F w (s.r, i) = some (s.total (point i)).1 ∧
        (Core.held (w.state (s.r, i)).1).map (·.secrets.handle) = some (s.name l) ∧
        Core.held (w.state (s.r, i)).1 = some ⟨⟨i, L.t s.r, L.n s.r, s.κ.table, s.name l, (s.total (point i)).1, 0⟩,
          fun _ => .idle, fun _ => none⟩ ∧ (w.state (s.r, i)).1.seat = (s.r, i) ∧ (w.state (s.r, i)).1.table = s.κ.table ∧
        ∀ j : Party, j ≠ i → j.val < L.n s.r →
          (w.state (s.r, i)).2.1.held j = F.prf (s.key (newNo i) (newNo j)) (.stored s.rid (min i j) (max i j))
      else share F w (s.r, i) = none
variable (g) in
/-- The state after the run at each new machine, honest or run by the adversary. -/
def Stored (s : Scene F) (change : Party → Values) (state : Seat L → (scheme F).State) : Prop :=
  ∀ i : Party, i.val < L.n s.r → let l := marked (·.val < L.n s.r) fun j => s.list g (point j) + change j
    (l i = some (s.list g (point i)) ∧ Passes (L.t s.r) (L.n s.r) fun j => (l j).getD 0) →
      Core.held (state (s.r, i)).1 = some ⟨⟨i, L.t s.r, L.n s.r, s.κ.table, s.name l, (s.total (point i)).1, 0⟩, fun _ => .idle, fun _ => none⟩ ∧
        (state (s.r, i)).1.seat = (s.r, i) ∧ (state (s.r, i)).1.table = s.κ.table ∧ ∀ j : Party, j ≠ i → j.val < L.n s.r →
          (state (s.r, i)).2.1.held j = F.prf (s.key (newNo i) (newNo j)) (.stored s.rid (min i j) (max i j))
theorem plays_stored (h : FairL C S r) (m : Matched k) (change) {loc : Seat L → (scheme F).State}
    (hl : ∀ s ∈ C, loc s = (start F C k κ a).state s) : Plays g (movingL F C κ.table S r change loc) (start F C k κ a) fun y =>
    Shape (κ.table, k.1) C 1792 (· = order F κ.table S r) y.2.log ∧ ∃ u, EndedL C g ⟨k, κ, a, S, r, u⟩ change y.2 ∧
      Stored g ⟨k, κ, a, S, r, u⟩ change (cur C y.2 y.1) := by
  have inj : Injective (request F κ.table S r).seat := seat_inj h.later.ne
  have cur₀ (s) : cur C (start F C k κ a) loc s = (start F C k κ a).state s := by
    unfold cur; split_ifs with c; exacts [hl s c, rfl]
  have hon {w : Conf F} {l' : Seat L → (scheme F).State} {s} (hs : s ∉ C) : cur C w l' s = w.state s := if_neg hs
  unfold movingL
  refine Plays.bind (roundL_all (loc := loc) (cmd' := (· = order F κ.table S r)) inj (shape_start k κ a) (by omega) (fun _ _ _ => id)
    nofun (fun _ _ e => (Sum.inl.inj e).symm) nofun fun b n => (cur₀ _).symm ▸ does_startL h b n) ?_
  rintro ⟨⟨y, l₁⟩, w₁⟩ ⟨sh, yes, no₁, -⟩
  dsimp only at sh no₁
  choose! o said u e₁ using fun b m => (yes b m).imp fun o v => And.intro v.1 v.2.1
  have began (b) (n : In (request F κ.table S r) b) (hb : (request F κ.table S r).seat b ∉ C) : w₁.log.Started _ 0 _ :=
    (yes b n).elim fun _ v => ⟨_, _, v.2.2 hb⟩
  clear yes
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have msg {P : Number → Prop} {x : Number → Msg kem.CT} {w : Conf F} {l' : Seat L → (scheme F).State} {n Q}
      (sh : Shape (κ.table, k.1) C n (· = order F κ.table S r) w.log)
      (small : n ≤ 2 ^ 20) (_ : ∀ b, P b → In s.q b) (spec) := roundL_all (g := g) (P := P) (Q := Q) (loc := l')
    (x := fun b => .inr (.inr (x b))) inj sh small nofun (fun _ => id) nofun nofun spec
  have y₁ (b) (n : In s.q b) : y b = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) :=
    (said b n).trans (congrArg some (e₁ b n).1)
  have nonces : (fun b => nonceIn (y b)) = marked (In s.q) s.nonce := funext fun b => by
    by_cases n : In s.q b
    · rw [y₁ b n, marked_pos n]; rfl
    · rw [(no₁ b n).1, marked_neg n]; rfl
  have caps (b) (n : In s.q b) : (fun c => capsulesIn (y c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1 := funext fun c => by
    by_cases v : In s.q c
    · rw [y₁ c v]
      show marked (s.q.Keyed c) (fun b => (s.sent c b).1) b = _
      by_cases x : s.q.Keyed b c
      · rw [marked_pos (keyed_symm n x), marked_pos x]
      · rw [marked_neg (mt (keyed_symm v) x), marked_neg x]
    · rw [(no₁ c v).1, marked_neg fun x : s.q.Keyed b c => v (x.2.symm.imp_left (·.1))]; rfl
  dsimp only
  rw [nonces]
  -- round 2
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b)) ∧
      s.At z.2 b (.joined (s.role b) s.rid) (s.Linked b)) sh (by omega) (fun _ => id) fun b n => by
    rw [caps b n]
    exact Scene.does_msg (s := s) (e₁ b n).2 fun ρ l => Sure.mono (acts_join (Scene.put_run ..) on_marked (marked_pos n) l.2)
      fun z ⟨e, l', d⟩ => have k : s.Linked b z.2 := ⟨⟨l'.1.trans l.1.1, l'.2.1.trans l.1.2.1, l'.2.2.trans l.1.2.2⟩,
          fun c v => (d c v).trans (by rw [l.1.1]; rfl)⟩
        ⟨by rw [e, ← k.tags]; rfl, z.2, by rw [e, Scene.put_put]; rfl, k⟩) ?_
  rintro ⟨⟨y, l₂⟩, w₂⟩ ⟨sh, yes₂, no₂, sub₂⟩
  dsimp only at sh yes₂ no₂ sub₂ ⊢
  have y₂ (b) (n : In s.q b) := said_of (yes₂ b n)
  -- round 3
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.points (fun i => if i ∈ low (L.t r) then none else
      (marked (·.val < L.n r) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b)) ∧
      s.At z.2 b .idle (s.Linked b))
      sh (by omega) (fun _ => .inl) fun b n => by
    rw [Scene.relayed (s := s) m (.inl n) n (fun _ => id) (fun c v => (y₂ c v).1) fun c v => (no₂ c v).1]
    refine Scene.does_gets (y₂ b (.inl n)).2 fun ρ l => ?_
    have := acts_deal (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
    rw [l.tags, l.tags] at this
    have str : marked (·.val < L.n r) (fun j => streamAt F ρ 0 b (newNo j) s.rid (j ∉ low (L.t r))) =
        marked (·.val < L.n r) (s.stream b.party) := funext fun j => by
      unfold marked
      split_ifs with v
      · beta_reduce
        rw [streamAt, l.2 _ ⟨fun e : newNo j = b => (new_high j).not_gt (e ▸ n.1), .inl (new_iff.2 v)⟩, Scene.stream, old_party n.1]
      · rfl
    have own : ((s.core b).put 0 (.joined (s.role b) s.rid)).held.elim 0 (·.secrets.share) = shares κ a b.party := by
      show (if (s.q.seat b).1 = 0 then _ else _ : Option (State E)).elim _ _ = _
      rw [if_pos (show (s.q.seat b).1 = 0 from if_pos n.1)]; rfl
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .blinds s.rid) = s.blinds b.party := by
      rw [l.1.coin, Scene.blinds, old_party n.1]
    dsimp only at this
    rw [own] at this
    unfold Scene.dealt
    exact coin ▸ str ▸ this) ?_
  rintro ⟨⟨y, l₃⟩, w₃⟩ ⟨sh, yes₃, no₃, sub₃⟩
  dsimp only at sh yes₃ no₃ sub₃ ⊢
  have y₃ (b) (n : s.q.Old b) := said_of (yes₃ b n)
  have apart {b} (n : s.q.New b) : ¬ s.q.Old b := fun v => n.1.not_gt v.1
  -- round 4
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.bytes (s.bytes b.party)) ∧
      s.At z.2 b (.added (s.role b) s.rid (s.total (point b.party)) (s.bytes b.party)) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => by
    have got : (fun j => pointsIn (y (oldNo j)) b.party) = marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r))
        fun j => s.dealt j (point b.party) + s.stream j b.party := funext fun j => by
      by_cases v : j ∈ S
      · rw [(y₃ _ (old_iff.2 v)).1, party_old]
        by_cases x : b.party ∈ low (L.t r)
        · exact (if_pos x).trans (marked_neg fun e => e.2 x).symm
        · exact (if_neg x).trans (by rw [marked_pos n.2, marked_pos ⟨v, x⟩]; rfl)
      · rw [(no₃ _ (mt old_iff.1 v)).1, marked_neg fun e => v e.1]; rfl
    rw [got, Scene.passed (s := s) m (.inr n) n (fun _ => .inl) (fun c v => congrArg tagsIn (y₃ c v).1) fun c v => (no₃ c v).1]
    refine Scene.does_gets ((no₃ b (apart n)).2 ▸ (y₂ b (.inr n)).2) fun ρ l => ?_
    have := acts_add (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
      (x := marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r)) fun j => s.dealt j (point b.party) + s.stream j b.party) on_marked
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .bytes s.rid) = s.bytes b.party := by
      rw [l.1.coin, Scene.bytes, new_party n.1]
    rw [l.tags] at this
    dsimp only [Scene.role] at this
    rw [coin, sum_congr rfl (g := fun j => s.dealt j (point b.party)) fun j v => ?_] at this
    · exact this
    have ne : oldNo j ≠ b := fun e => n.1.not_gt (e ▸ j.2)
    have str (d) : streamAt F ρ 0 b (oldNo j) s.rid (@decide (¬ b.party ∈ low (L.t s.q.new)) d) = s.stream j b.party := by
      rw [streamAt, l.2 _ ⟨ne, .inr ⟨old_iff.2 v, n.1⟩⟩, Scene.stream, new_party n.1, Scene.key_symm m ne, min_comm, max_comm]; congr
    rw [str]
    by_cases x : b.party ∈ low (L.t r)
    · exact (if_pos x).trans ((curve_low _ _ x).trans (by rw [marked_pos n.2]; rfl)).symm
    · rw [marked_pos ⟨v, x⟩]; exact (if_neg x).trans (add_sub_cancel_right ..)) ?_
  rintro ⟨⟨y, l₄⟩, w₄⟩ ⟨sh, yes₄, no₄, sub₄⟩
  dsimp only at sh yes₄ no₄ sub₄ ⊢
  have y₄ (b) (n : s.q.New b) := said_of (yes₄ b n)
  have listed {γ : Type} {y : Number → Said kem.CT} {f : Said kem.CT → Option γ} {v : Party → γ} (none' : f none = none)
      (yes : ∀ b, s.q.New b → f (y b) = some (v b.party)) (no : ∀ b, ¬ s.q.New b → y b = none) :
      (fun i => f (y (newNo i))) = marked (·.val < L.n r) v := funext fun i => by
    by_cases x : i.val < L.n r
    · rw [yes _ (new_iff.2 x), party_new, marked_pos x]
    · rw [no _ (mt new_iff.1 x), none', marked_neg x]
  rw [listed (f := bytesIn) rfl (fun b n => congrArg bytesIn (y₄ b n).1) fun b n => (no₄ b n).1]
  -- round 5
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.New .weights s.view fun _ => b)) ∧
      s.At z.2 b (.weighed (s.role b) s.rid s.view (s.total (point b.party)) (s.weights g)) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => Scene.does_gets (y₄ b n).2 fun ρ l =>
        l.tags .. ▸ acts_weigh (Scene.put_run ..) on_marked (marked_pos n.2)) ?_
  rintro ⟨⟨y, l₅⟩, w₅⟩ ⟨sh, yes₅, no₅, sub₅⟩
  dsimp only at sh yes₅ no₅ sub₅ ⊢
  have y₅ (b) (n : s.q.New b) := said_of (yes₅ b n)
  -- round 6
  refine Plays.bind (msg (Q := fun b z => z.1 = .inr (.list (s.list g (point b.party))) ∧
      s.At z.2 b (.listed (s.role b) s.rid s.view (s.total (point b.party)).1 (s.list g (point b.party))) (s.Linked b))
      sh (by omega) (fun _ => .inr) fun b n => by
    rw [Scene.relayed (s := s) m (.inr n) n (fun _ => .inr) (fun c v => (y₅ c v).1) fun c v => (no₅ c v).1]
    exact Scene.does_gets (y₅ b n).2 fun ρ l => l.tags .. ▸ acts_list (Scene.put_run ..)) ?_
  rintro ⟨⟨y, l₆⟩, w₆⟩ ⟨sh, yes₆, no₆, sub₆⟩
  dsimp only at sh yes₆ no₆ sub₆ ⊢
  have y₆ (b) (n : s.q.New b) := said_of (yes₆ b n)
  have bare (i : Party) : (s.core (newNo i)).held = none := if_neg (by rw [seat_new]; exact h.later.ne')
  rw [show (fun i => (listIn (y (newNo i))).map (· + change i)) = marked (·.val < L.n r) fun j => s.list g (point j) + change j from
    funext fun i => by
      rw [congrFun (listed (f := listIn) (v := fun i => s.list g (point i)) rfl (fun b n => congrArg listIn (y₆ b n).1) fun b n => (no₆ b n).1) i]
      unfold marked; split_ifs <;> rfl]
  generalize hl : (marked (·.val < L.n r) fun j => s.list g (point j) + change j) = l
  -- round 7
  refine Plays.bind (msg (Q := fun b z => if l b.party = some (s.list g (point b.party)) ∧ Passes (L.t r) (L.n r) fun j => (l j).getD 0
      then (∃ t, z.1 = .inr (.stored t)) ∧ z.2.1 = { (s.core b).put 0 .idle with held := some ⟨⟨b.party, L.t r, L.n r,
          κ.table, s.name l, (s.total (point b.party)).1, 0⟩, fun _ => .idle, fun _ => none⟩ } ∧
        ∀ j : Party, j ≠ b.party → j.val < L.n r →
          z.2.2.1.held j = F.prf (s.key b (newNo j)) (.stored s.rid (min b.party j) (max b.party j))
      else Core.held z.2.1 = none) sh (by omega) (fun _ => .inr) fun b n => Scene.does_msg (y₆ b n).2 fun ρ lk => by
    have none' : (s.core b).held = none := new_party n.1 ▸ bare _
    split_ifs with ok
    · refine Sure.mono (acts_storeFull (Scene.put_run ..) ⟨hl ▸ on_marked, ok.1, ok.2, Option.isNone_iff_eq_none.2 none'⟩)
        fun z v => ⟨v.1.imp fun _ => congrArg _, by rw [v.2.1, Scene.put_put]; rfl, fun j ne lt => ?_⟩
      rw [v.2.2 j ne, lk.2 _ ⟨fun e => ne (by rw [← e, party_new]), .inl (new_iff.2 lt)⟩]
    · exact Sure.mono (acts_refuse (Scene.put_run ..) ok) (by rintro _ rfl; exact none')) ?_
  rintro ⟨⟨y, l₇⟩, w₇⟩ ⟨sh, yes₇, no₇, sub₇⟩
  dsimp only at sh yes₇ no₇ sub₇
  have still (b) (n : ¬ s.q.New b) : cur C w₇ l₇ (s.q.seat b) = cur C w₃ l₃ (s.q.seat b) :=
    (no₇ b n).2.trans ((no₆ b n).2.trans ((no₅ b n).2.trans (no₄ b n).2))
  have never (b) (n : ¬ In s.q b) : cur C w₇ l₇ (s.q.seat b) = (start F C k κ a).state (s.q.seat b) :=
    (still b fun v => n (.inr v)).trans ((no₃ b fun v => n (.inl v)).2.trans ((no₂ b n).2.trans ((no₁ b n).2.trans (cur₀ _))))
  refine ⟨sh, u, ⟨fun b n hb => ?_, fun j hj => ?_, fun i v hi => ?_, fun i v hi => ?_⟩, fun i v => ?_⟩
  · obtain ⟨_, _, e⟩ := began b n hb
    exact ⟨_, _, sub₇ (sub₆ (sub₅ (sub₄ (sub₃ (sub₂ e)))))⟩
  · have e : (0, j) = s.q.seat (oldNo j) := (seat_old (q := s.q) j).symm
    have low : ¬ s.q.New (oldNo j) := fun v => v.1.not_gt j.2
    have core : (s.core (oldNo j)).held.map (·.secrets.share) = some (shares κ a j) := by rw [Scene.core, ← e]; rfl
    unfold share
    rw [e, ← hon (l' := l₇) (e ▸ hj)]
    by_cases v : s.q.Old (oldNo j)
    · obtain ⟨ρ, e', -⟩ := (y₃ _ v).2
      rw [(still _ low).trans e']; exact core
    · rw [never _ fun x => x.elim v low]; exact core
  · have hsq : s.q.seat (newNo i) ∉ C := by rw [seat_new]; exact hi
    have nv : cur C w₇ l₇ (s.q.seat (newNo i)) = (start F C k κ a).state (s.q.seat (newNo i)) :=
      never (newNo i) fun x => x.elim (fun x => (new_high i).not_gt x.1) fun x => v.not_gt (new_iff.1 x)
    have nv' : w₇.state (s.q.seat (newNo i)) = (start F C k κ a).state (s.q.seat (newNo i)) := (if_neg hsq).symm.trans nv
    show Option.map _ (Core.held (w₇.state (r, i)).1) = none
    rw [show ((r, i) : Seat L) = s.q.seat (newNo i) from (seat_new (q := s.q) i).symm, nv']
    exact congrArg _ (bare i)
  · obtain ⟨o, -, z, e⟩ := yes₇ _ (new_iff.2 v)
    obtain ⟨ρ, e', -⟩ := (y₆ _ (new_iff.2 v)).2
    have hs : (request F κ.table S r).seat (newNo i) ∉ C := by rw [seat_new]; exact hi
    simp only [cur, if_neg hs] at z e'
    have e := e hs
    rw [e'] at e
    rw [seat_new, party_new] at *
    subst hl
    dsimp only
    split_ifs at z ⊢ with ok
    · obtain ⟨⟨t, rfl⟩, st, ring⟩ := z
      refine ⟨⟨_, _, _, e, .head _⟩, ?_, ?_, ?_, ?_, ?_, ring⟩
      · unfold share; erw [st]; rfl
      · erw [st]; rfl
      · erw [st]
      · erw [st]; exact seat_new (q := s.q) i
      · erw [st]; rfl
    · exact congrArg _ z
  · obtain ⟨o, -, z, -⟩ := yes₇ _ (new_iff.2 v)
    rw [seat_new, party_new] at z
    subst hl
    intro _ ok
    obtain ⟨-, st, ring⟩ := (if_pos ok).mp z
    refine ⟨?_, ?_, ?_, ring⟩
    · erw [st]
    · erw [st]; exact seat_new (q := s.q) i
    · erw [st]; rfl
theorem plays_movingL (h : FairL C S r) (m : Matched k) (change) {loc : Seat L → (scheme F).State}
    (hl : ∀ s ∈ C, loc s = (start F C k κ a).state s) : Plays g (movingL F C κ.table S r change loc) (start F C k κ a) fun y =>
    Shape (κ.table, k.1) C 1792 (· = order F κ.table S r) y.2.log ∧ ∃ u, EndedL C g ⟨k, κ, a, S, r, u⟩ change y.2 :=
  Sure.mono (plays_stored h m change hl) fun _ v => ⟨v.1, v.2.imp fun _ e => e.1⟩
end Graupel.Reshare.Control
