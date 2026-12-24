import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Owes
/-! # The pads carry the move: an order to a party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Graupel.Keygen.Whole (Padded Halves Public View honest lead)
open Graupel.Keygen.Whole.Mirror (with_left)
open Graupel.Keygen.Links (Tools Peer Views Seat Order Message)
open Wire (Vault)
open Wire.Laying (only_each)
open Back.Gather (Low known)
open Back.Gather.Carry (bind_one)
open NetBack.Carry (share_move)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public}
  {d : Keygen.Whole.Drawn} {c : Halves} {o : Padded} {e : Wire.Spare} {y : Tapes} {h : Party} {ν m : Tallies} {G : Spot Λ → Padded}
  {u : Stage Λ} {a b : Sheet Λ U} {i : Party} {r : Order Λ}

/-! ## The parts of an order -/
def unheld (z : Result Λ) : Result Λ := (z.1, z.2.1, { z.2.2 with held := 0 })
variable (T N F P d c e y u i r) in
def tail (z : Result Λ × Vault Λ) : Lower Λ T N F (Option Message × Stage Λ) :=
  let k := u.desk; let a := k.seats i; let a' := { z.1.2.2 with held := a.held }
  let u := { u with read := if z.1.1.isSome then update u.read i (update (u.read i) a'.round (a'.hist, a'.view)) else u.read }
  if z.1.1.isSome ∧ ¬ Echoed N { k with vault := z.2 } i r a' then
    pure (none, { u with desk := { k with seats := update k.seats i { a with round := 0 }, vault := z.2 } }) else
  let k' := { k with seats := update k.seats i a', vault := z.2
                     said := if z.1.1.isSome then update k.said i (update (k.said i) a'.round (a'.hist, a'.view)) else k.said }
  (z.1.2.1.filter fun _ => k.handle.isNone).elim (pure (z.1.1.elim (none, { u with desk := k' }) fun m =>
      let x := exacted T (y i).1 a' m; (some x.2, { u with desk := { k' with seats := update k'.seats i x.1 } }))) fun p => do
    let keys ← k.keys N 0 e (relay T N F P); let v := a.view
    let x ← spread T N (relay T N F P) k (fun _ => True) fun j => coefficientElement fun n => v.opened (.ok n) + (k.seats j).points.1 n
    lower N (call (Sum.inl (Sum.inl (Sum.inr (Back.settle d.made c v (Back.totalOf d v) x keys (some p.handle))))))
    pure (z.1.1, { u with desk := { k' with handle := p.handle } })
variable (u i) in
def rows (l : Party) : Keygen.Whole.Held := (u.desk.seats i).held + if i = l then u.move.getD 0 else 0
theorem ordered_eq (l : Party) : (ordered N loads P d c o e y l u i r : Lower Λ T N F _) = primed y u.desk i r >>= fun _ =>
    (before T N loads (u.desk.seats i) r).serve (keeping N P o e u.desk.fallen l) u.desk.vault >>= fun z =>
      (unheld <$> after T N (rows u i l) z.1).serve (keeping N P o e u.desk.fallen l) z.2 >>= tail T N F P d c e y u i r := by
  unfold ordered
  dsimp only
  refine congrArg _ (funext fun _ => ?_)
  rw [step_eq, serve_seq, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun z => ?_)
  rw [serve_map, bind_map_left]
  rfl
theorem only_ite {Q α : Type} {R : Q → Type} {A : Q → Prop} {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (hp : Only A p) (hq : Only A q) :
    Only A (ite c p q) := by split_ifs <;> assumption
theorem primed_plain : Only Plain (primed y u.desk i r : Lower Λ T N F _) := by
  unfold primed
  split
  · split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  · dsimp only; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  · trivial
theorem tail_plain (z) : Only Plain (tail T N F P d c e y u i r z) := by
  unfold tail
  dsimp only
  refine iteInduction (fun _ => trivial) fun _ => ?_
  cases z.1.2.1.filter fun _ => u.desk.handle.isNone
  · trivial
  refine Only.bind (.map _ (only_each fun i => only_each fun j => ?_)) fun _ => Only.bind (.map _ (only_each fun i => ?_)) fun _ =>
    ⟨nofun, fun _ => trivial⟩
  · exact only_ite (.map _ (only_ite ⟨cell_far _ _ _ _, fun _ => trivial⟩ trivial)) trivial
  · exact only_ite (.map _ (only_each fun j => only_ite (.map _ (real_plain (x := .inr (.point ..)) trivial _)) trivial)) trivial
variable (u i) in
/-- The state after an order, where the step ended in the state s on the store w and sent says whether it gave a message. -/
structure Ended (sent : Bool) (s : Seat Λ) (w : Vault Λ) (u' : Stage Λ) : Prop where
  move : u'.move = u.move
  fallen : u'.desk.fallen = u.desk.fallen
  vault : u'.desk.vault = w
  read : u'.read = if sent then update u.read i (update (u.read i) s.round (some (s.hist, s.view))) else u.read
  others : ∀ j, j ≠ i → u'.desk.seats j = u.desk.seats j
  own : let s' := u'.desk.seats i; s'.me = (u.desk.seats i).me ∧ sent ∧ s'.round = 0 ∨ s'.me = s.me ∧ s'.round = s.round ∧ s'.hist = s.hist ∧ s'.view = s.view
theorem tail_ended (z) : Leaves (fun x => Ended u i z.1.1.isSome z.1.2.2 z.2 x.2) (tail T N F P d c e y u i r z) := by
  unfold tail
  dsimp only
  refine iteInduction (fun q => ⟨rfl, rfl, rfl, rfl, fun j n => update_of_ne n .., .inl (by dsimp only; rw [update_self]; exact ⟨rfl, q.1, rfl⟩)⟩) fun _ => ?_
  cases z.1.2.1.filter fun _ => u.desk.handle.isNone
  · rcases z with ⟨⟨_ | x, z⟩, w⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun j n => update_of_ne n .., .inr (by dsimp only [Option.elim_none]; rw [update_self]; exact ⟨rfl, rfl, rfl, rfl⟩)⟩
    refine ⟨rfl, rfl, rfl, rfl, fun j n => (update_of_ne n ..).trans (update_of_ne n ..), .inr ?_⟩
    dsimp only [Option.elim_some]
    rw [update_self]
    unfold exacted
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      ⟨rfl, rfl, rfl, rfl, fun j n => update_of_ne n .., .inr (by dsimp only; rw [update_self]; exact ⟨rfl, rfl, rfl, rfl⟩)⟩

theorem leaves_served {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {A : α → Prop} (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (hp : Leaves A p) (s : σ) : Leaves (fun r => A r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Hop.leaves_bind (p := k x s) (Hop.leaves_true _) fun r _ => ih r.1 (hp _) r.2

/-! ## The order of the run after an order -/
theorem Sound.quiet {l : Low U} (s : Sound P u l) {x w u'} (q : Ended u i false x w u') (v : Stays (fun _ => False) u.desk.vault w)
    (same : x.me = (u.desk.seats i).me ∧ x.hist = (u.desk.seats i).hist ∧ x.view = (u.desk.seats i).view)
    (round : x.round = (u.desk.seats i).round ∨ x.round = 0 ∧ 22 ≤ (u.desk.seats i).round) :
    Sound P u' l := by
  have read : u'.read = u.read := q.read
  have own : (u'.desk.seats i).me = (u.desk.seats i).me ∧ ((u'.desk.seats i).round = 0 ∧ (22 ≤ (u.desk.seats i).round ∨ (u.desk.seats i).round = 0) ∨
      (u'.desk.seats i).round = (u.desk.seats i).round ∧ (u'.desk.seats i).hist = (u.desk.seats i).hist ∧ (u'.desk.seats i).view = (u.desk.seats i).view) := by
    rcases q.own with ⟨-, x₂, -⟩ | ⟨x₁, x₂, x₃, x₄⟩
    · cases x₂
    · exact ⟨x₁.trans same.1, round.elim (fun n => .inr ⟨x₂.trans n, x₃.trans same.2.1, x₄.trans same.2.2⟩) fun n => .inl ⟨x₂.trans n.1, .inl n.2⟩⟩
  have all (j) : (u'.desk.seats j).me = (u.desk.seats j).me ∧ ((u'.desk.seats j).round = 0 ∧ (22 ≤ (u.desk.seats j).round ∨ (u.desk.seats j).round = 0) ∨
      (u'.desk.seats j).round = (u.desk.seats j).round ∧ (u'.desk.seats j).hist = (u.desk.seats j).hist ∧ (u'.desk.seats j).view = (u.desk.seats j).view) := by
    by_cases n : j = i
    · exact n ▸ own
    · rw [q.others j n]; exact ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  refine ⟨fun j => (all j).1.trans (s.me j), fun n j => ?_, fun j n => ?_, fun j => by rw [q.vault, v.2.1, q.fallen]; exact s.out j,
    fun j n n' => ?_, fun j ι d' v' k => ?_, fun j n n' => ?_⟩ <;> rcases (all j).2 with ⟨x₁, x₂⟩ | ⟨x₁, x₂, x₃⟩
  · have := s.idle (q.move ▸ n) j; omega
  · exact x₁.trans (s.idle (q.move ▸ n) j)
  · omega
  · rw [x₃, read]; exact s.blank j (x₁ ▸ n)
  · omega
  · rw [x₂, x₃, x₁]; exact s.now j (x₁ ▸ n) (x₁ ▸ n')
  · exact ⟨(s.reads j ι d' v' (read ▸ k)).1, .inl x₁⟩
  · rw [x₁]; exact s.reads j ι d' v' (read ▸ k)
  · omega
  · rw [q.vault, v.2.2 j id]; exact s.unvowed j (x₁ ▸ n) (x₁ ▸ n')
theorem Sound.sent {l : Low U} (s : Sound P u l) {x w u'} (q : Ended u i true x w u') (me : x.me = (u.desk.seats i).me)
    (round : x.round = (u.desk.seats i).round + 1) (low : 23 ≤ x.round) (view : x.round ≤ 31 → Views (known P l) x.hist.2 x.round x.view)
    (out : ∀ j, w.store.2 j ⊆ u.desk.fallen) (vowed : ∀ j, ¬ (j = i ∧ x.round = 30) → w.store.1.vowed j = u.desk.vault.store.1.vowed j) :
    Sound P u' l := by
  have read : u'.read = update u.read i (update (u.read i) x.round (some (x.hist, x.view))) := q.read
  refine ⟨fun j => ?_, fun n j => ?_, fun j n => ?_, fun j => by rw [q.vault, q.fallen]; exact out j, fun j n n' => ?_, fun j ι d' v' k => ?_,
    fun j n n' => ?_⟩
  on_goal 2 => have := s.idle (q.move ▸ n) i; omega
  all_goals by_cases p : j = i
  all_goals first | subst p | rw [q.others j p] at *
  · exact (q.own.elim And.left fun z => z.1.trans me).trans (s.me _)
  · exact s.me j
  · rcases q.own with ⟨-, -, z⟩ | ⟨-, z, -⟩ <;> omega
  · rw [read, update_of_ne p]; exact s.blank j n
  · rcases q.own with ⟨-, -, z⟩ | ⟨-, z₁, z₂, z₃⟩
    · omega
    · rw [z₁, z₂, z₃]; exact view (z₁ ▸ n')
  · exact s.now j n n'
  · rw [read, update_self] at k
    by_cases t : ι = x.round
    · subst t; rw [update_self] at k; cases k
      exact ⟨view, q.own.imp (·.2.2) fun z => z.2.1.ge⟩
    · rw [update_of_ne t] at k
      obtain ⟨z₁, z₂⟩ := s.reads _ ι d' v' k
      exact ⟨z₁, q.own.imp (·.2.2) fun z => by omega⟩
  · rw [read, update_of_ne p] at k; exact s.reads j ι d' v' k
  · have z : (u'.desk.seats j).round = x.round := q.own.elim (fun z => by have := z.2.2; omega) fun z => z.2.1
    rw [q.vault, vowed j fun t => by omega]; exact s.unvowed j (by omega) (by omega)
  · rw [q.vault, vowed j fun t => p t.1]; exact s.unvowed j n n'

/-! ## The order on the two tables -/
variable (N P o ν m u) in
/-- The answers and the states are equal, and the tables differ by what is left to move. -/
def Both {α : Type} (r r' : (α × Stage Λ) × Sheet Λ U) : Prop := r.1 = r'.1 ∧ r'.1.2.move = u.move ∧ r'.1.2.desk.fallen = u.desk.fallen ∧
  Sound P r'.1.2 r'.2.2 ∧ ∃ G, Pair G r.2 r'.2 ∧ Owes N o ν m G r'.1.2 r'.2.1
theorem moved_sum {M : Type} [AddCommGroup M] (X D o : M) (p q t : Prop) {_ : Decidable p} {_ : Decidable q} {_ : Decidable t}
    {_ : Decidable (p ∧ t)} {_ : Decidable (q ∧ t)} : X + (if p then 1 else 0 : ℤ) • D + (if p ∧ t then o else 0) +
      ((if q then 1 else 0) - if p then 1 else 0 : ℤ) • (D + if t then o else 0) = X + (if q then 1 else 0 : ℤ) • D + if q ∧ t then o else 0 := by
  by_cases p <;> by_cases q <;> by_cases t <;> simp [*] <;> abel
theorem rows_sum (s : Seat Λ) (me : s.me = i) {ι} (l : Party) : Seat.share T { s with held := rows u i h } (key ι) + (if s.me = h ∧ ι = 23 then o else 0) +
      ((if i = l then 1 else 0) - if i = h then 1 else 0 : ℤ) • pay o u ι s.view =
    Seat.share T { s with held := rows u i l } (key ι) + if s.me = l ∧ ι = 23 then o else 0 := by
  have one (l : Party) : rows u i l = (u.desk.seats i).held + (if i = l then 1 else 0 : ℤ) • u.move.getD 0 := by
    unfold rows; split_ifs <;> simp
  have two : NetBack.added (u.move.getD 0) ι s.view = s.view.share (u.move.getD 0) 0 0 (key ι) := by
    unfold NetBack.added key; split_ifs <;> rfl
  simp only [Seat.share, one, share_move, pay, two, me]
  generalize s.view.share (u.move.getD 0) 0 0 (key ι) = D
  generalize s.view.share (u.desk.seats i).held _ _ (key ι) = X
  exact moved_sum X D o _ _ _
theorem ended (H z) (K : (x : Wire.Laying.Asked Λ) → Vault Λ → Lower Λ T N F (Wire.Laying.Told Λ x × Vault Λ)) (w : Vault Λ) {α : Type}
    (f : Result Λ × Vault Λ → Lower Λ T N F α) : (unheld <$> after T N H (.inl z)).serve K w >>= f = f (unheld z, w) := rfl
theorem mapped {α β γ : Type} (f : α → β) (p : Keygen.Links.Steps Λ α)
    (K : (x : Wire.Laying.Asked Λ) → Vault Λ → Lower Λ T N F (Wire.Laying.Told Λ x × Vault Λ)) (w : Vault Λ) (g : β × Vault Λ → Lower Λ T N F γ) :
    (f <$> p).serve K w >>= g = p.serve K w >>= fun r => g (f r.1, r.2) := by rw [serve_map, bind_map_left]
theorem ordered_both (keep : Retains U) (s : NetBack.Carry.Stream N h ν u.desk.fallen m) (hi : i ∈ honest N u.desk.fallen)
    (sound : Sound P u b.2) (pair : Pair G a b) (owes : Owes N o ν m G u b.1) : Coupled (Both N P o ν m u) 1 0
      (lawWith (sheets U) (ordered N loads P d c o e y h u i r) a) (lawWith (sheets U) (ordered N loads P d c o e y (lead N u.desk.fallen) u i r) b) := by
  rw [ordered_eq, ordered_eq, lawWith_seq, lawWith_seq]
  refine bind_one (plain_both (P := P) (S := fun _ => False) keep owes.flat primed_plain pair) ?_
  rintro ⟨_, a₁⟩ ⟨_, b₁⟩ ⟨-, pair, later⟩
  replace sound := sound.mono later.grows
  replace owes := owes.still (u' := u) rfl rfl rfl rfl rfl later
  obtain ⟨plain, same⟩ := serve_plain (P := P) (o := o) (e := e) (C := u.desk.fallen) (l := h) (F := F)
    (before_padless (T := T) (N := N) (loads := loads) (u.desk.seats i) r) (lead N u.desk.fallen) u.desk.vault
  dsimp only at pair later sound owes ⊢
  rw [lawWith_seq, lawWith_seq, ← same]
  refine bind_one (with_left (plain_both (P := P) (S := fun _ => False) keep owes.flat plain pair) (before_came (P := P) keep _ r _ a₁
    (fun n => (sound.blank i (.inr n)).1) (pair.low ▸ sound.now i))) ?_
  rintro ⟨⟨z, w⟩, a₂⟩ ⟨_, b₂⟩ ⟨came, rfl, pair, later⟩
  replace sound := sound.mono later.grows
  replace owes := owes.still (u' := u) rfl rfl rfl rfl rfl later
  dsimp only at came pair later sound owes ⊢
  rw [pair.low] at came
  have me := sound.me i
  have close {G' : Spot Λ → Padded} {a₃ b₃ : Sheet Λ U} (z : Result Λ × Vault Λ) (pair : Pair G' a₃ b₃) (flat : ∀ c, ¬ IsPad c → G' c = 0)
      (done : ∀ u' b', Ended u i z.1.1.isSome z.1.2.2 z.2 u' → Later P (fun _ => False) b₃ b' → Sound P u' b'.2 ∧ Owes N o ν m G' u' b'.1) :
      Coupled (Both N P o ν m u) 1 0 (lawWith (sheets U) (tail T N F P d c e y u i r z) a₃) (lawWith (sheets U) (tail T N F P d c e y u i r z) b₃) :=
    (with_left (plain_both (P := P) (S := fun _ => False) keep flat (tail_plain z) pair) (lawWith_leaves (tail_ended z) _)).mono
      (fun x x' ⟨q, v₁, v₂, v₃⟩ => by
        rw [v₁] at q
        exact ⟨v₁, q.move, q.fallen, (done _ _ q v₃).1, G', v₂, (done _ _ q v₃).2⟩) le_rfl le_rfl
  cases came with
  | still v => rw [ended, ended]; exact close (_, w) pair owes.flat fun u' b' q later => ⟨(sound.mono later.grows).quiet q v ⟨rfl, rfl, rfl⟩ (.inl rfl),
      owes.still q.read q.move q.fallen (q.vault ▸ v.1) (q.vault ▸ v.2.1) later⟩
  | stop v n => rw [ended, ended]; exact close (_, w) pair owes.flat fun u' b' q later => ⟨(sound.mono later.grows).quiet q v ⟨rfl, rfl, rfl⟩ (.inr ⟨rfl, n⟩),
      owes.still q.read q.move q.fallen (q.vault ▸ v.1) (q.vault ▸ v.2.1) later⟩
  | store v x p s' n n' me' =>
    have out (j) : w.store.2 j ⊆ u.desk.fallen := v.2.1 ▸ sound.out j
    have far (z) : ¬ Near N w.store i s'.round s'.hist z := fun k => by have := top_of k.1; omega
    have view : s'.round ≤ 31 → Views (known P b₂.2) s'.hist.2 s'.round s'.view := fun k => by omega
    have flat (c) : raised N o ν m G u i s'.round s'.hist s'.view w.store c = G c := if_neg (far c)
    rw [ended, ended]
    refine close (_, w) pair owes.flat fun u' b' q later => ⟨(sound.mono later.grows).sent q me' (by dsimp only [unheld]; omega)
      (by dsimp only [unheld]; omega) (fun k => by dsimp only [unheld] at k; omega) out fun j _ => v.2.2 j id, funext flat ▸ ?_⟩
    refine raised_owes s sound owes hi (out i) view (Option.eq_none_iff_forall_ne_some.2 fun ⟨d', v'⟩ k => ?_) q.read q.move q.fallen
      (q.vault ▸ rfl) (q.vault ▸ rfl) (fun r _ _ => ⟨congrFun v.1 r, congrFun v.2.1 r⟩) (later.mono fun _ => False.elim) fun z k => (far z k).elim
    have := (sound.reads i _ d' v' k).2; omega
  | speak x ι me' n low top view vowed out others =>
    have mx : x.me = i := me'.trans me
    rw [me] at out others
    have outs (j) : w.store.2 j ⊆ u.desk.fallen := by
      by_cases p : j = i
      · subst p; exact out.elim id fun k => k ▸ sound.out j
      · rw [(others j (.inl p)).2]; exact sound.out j
    have eq (H) : unheld <$> after T N H (.inr (x, ι)) = (fun z => (some z.1, none, z.2)) <$> reheld 0 <$> Seat.speak T N { x with held := H } ι := by
      rw [after, Functor.map_map, Functor.map_map]; rfl
    have flat (c) (p : ¬ IsPad c) : raised N o ν m G u i ι x.hist x.view w.store c = 0 :=
      (if_neg fun k : Near N w.store i ι x.hist c => let ⟨_, _, _, k⟩ := k; p (k ▸ spot_pad ..)).trans (owes.flat c p)
    rw [eq, eq, mapped (fun z : Message × Seat Λ => (some z.1, none, z.2)), mapped (fun z : Message × Seat Λ => (some z.1, none, z.2)),
      lawWith_seq, lawWith_seq]
    obtain ⟨said, quiet⟩ := speak_said (T := T) (N := N) x low top (rows u i h)
    refine bind_one (with_left (with_left (speak_both (P := P) keep flat (raised_pair s sound owes hi (outs i) (fun _ => view) pair) x low top w
      (fun k => by rw [vowed, mx]; exact sound.unvowed i (by omega) (by omega)) _ _ fun k => ?_)
      (lawWith_leaves (serve_stays (.map _ quiet) w) _)) (lawWith_leaves (P := fun z => Said x ι z.1) ?_ _)) ?_
    · rw [mx, raised_sum s hi k, NetBack.Carry.extra, ← mx]; simpa only [mx] using rows_sum (u := u) (h := h) (o := o) (T := T) x mx (lead N u.desk.fallen)
    · exact leaves_served _ _ (Hop.leaves_bind said fun _ => id) _
    rintro ⟨⟨z, w'⟩, a₃⟩ ⟨_, b₃⟩ ⟨⟨s₁, s₂, s₃, s₄⟩, stays, rfl, pair, later, there⟩
    dsimp only at s₁ s₂ s₃ s₄ stays pair later there ⊢
    rw [mx] at later there stays
    refine close (_, w') pair flat fun u' b' q later' => ⟨(sound.mono (later.grows.trans later'.grows)).sent q (s₁.trans me') (s₂.trans n) (s₂ ▸ low)
      (fun _ => by dsimp only; rw [s₂, s₃, s₄]; exact view.mono (later.grows.trans later'.grows)) (stays.2.1 ▸ outs)
      fun j k => (stays.2.2 j (by rwa [← s₂])).trans (congrFun vowed j), ?_⟩
    refine raised_owes s sound owes hi (outs i) (fun _ => view) (Option.eq_none_iff_forall_ne_some.2 fun ⟨d', v'⟩ k => ?_)
      (by rw [← s₂, ← s₃, ← s₄]; exact q.read) q.move q.fallen (q.vault ▸ stays.1) (q.vault ▸ stays.2.1) (fun r ι' k => others r ?_)
      (later.trans (later'.mono fun _ => False.elim)) fun z k => later'.keeps z (let ⟨_, _, _, k⟩ := k; k ▸ spot_pad ..) (there z k)
    · have := (sound.reads i _ d' v' k).2; omega
    · by_cases p : r = i
      · exact .inr fun t => k (p ▸ (sound.blank i (.inr t)).2 ι')
      · exact .inl p
end Graupel.Adaptive.Keygen.RoundsBack.Carry
