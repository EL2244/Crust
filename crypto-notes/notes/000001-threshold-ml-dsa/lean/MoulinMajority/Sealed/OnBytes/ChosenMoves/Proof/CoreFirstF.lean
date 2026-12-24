import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreFirstE
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open Both
open MoulinMajority.Sealed.OnBytes.Core (lookup_at lookup_ne lookup_mem)
variable {w : Both W} {m : ℕ} {g : Fix G} {i : Party G} {o : Origin G} {d : Dict G} {z : GameState G} {used : Used G}

theorem shut_pair {j : Party G} (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) : Shut (pairOf i j) := by
  rcases le_total i j with u | u <;> simp [Shut, pairOf, u, hi, hj]
theorem rights_binds {x : Sown G} (l : List (Fin 64)) {u : Shelf G} (free : u.Free x) :
    rights g (l.mapM fun c => aid (.bindSeed x c)) (d, z, u, used) = .pure (l.map fun c => base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c),
      d, z, { u with sown := u.sown ++ l.map fun _ => (x, seeds g x) }, used) := by
  induction l generalizing u with
  | nil => simp only [List.map_nil, List.append_nil]; exact rights_pure ..
  | cons c l ih =>
    have one : rights g (aid (.bindSeed x c)) (d, z, u, used) =
        .pure (base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c), d, z, { u with sown := u.sown ++ [(x, seeds g x)] }, used) := by
      rw [rights_aid, Aid.under, if_neg (by simpa using free)]; exact PMF.pure_map ..
    rw [List.mapM_cons, rights_then _ one, rights_then _ (ih (u := { u with sown := u.sown ++ [(x, seeds g x)] }) fun y m e =>
      (List.mem_append.1 m).elim (free y · e) fun m => by rw [List.mem_singleton.1 m])]
    simp only [List.append_assoc, List.map_cons, List.singleton_append]; exact rights_pure ..
theorem rights_bindKey {rid q u} (h : Shut q) : rights g (aid (.bindKey rid q)) (d, z, u, used) = .pure (base g (.bindKey (cellAt g (.key rid q)) rid (nums none ∅ q.1 q.2)), d, z, u, used) := by
  rw [rights_aid, Aid.under, if_neg (by simpa using h)]; exact PMF.pure_map ..
theorem inv_free (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) : w.u.Free o.x := fun y my e => by
  obtain ⟨-, o', eo, -, a'⟩ := h.static.sown y my
  rw [← eo] at a' e ⊢
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact At.sown A a' (by rw [e₁, a.1]; exact a) (Prod.mk.inj e₂).2
/-- The message of round 2 is open, and the seeds are known. -/
theorem inv_said (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) {l : List (Fin 64)} (bt : l ≠ [] → isBatch o.t) :
    (w.richer w.B.roots w.B.dealt w.B.base (((o.x.th, i), w.msg o []) :: w.B.said) w.d w.z (w.u.sown ++ l.map fun _ => (o.x, seeds w.g o.x)) w.used).Inv m := by
  refine h.more A (.refl _) (.refl _) (.cons fun y u => ?_) (fun y c u => by rw [List.lookup_append, u]; rfl) rfl (List.Subset.refl _) h.static.tidy h.static.room
    h.static.caps (fun y u => (List.mem_append.1 u).elim (h.static.sown y) fun u => ?_) (fun _ => .inl) (fun v j y u => ?_) (fun _ _ _ => ⟨fun _ _ _ => id, fun _ _ => id⟩)
    (fun _ _ _ => .inl) h.runs.dealt h.runs.roots h.runs.sids h.runs.once
  · rcases h.tags.true _ _ _ u with ⟨o', H, a', -, -, rfl, -⟩ | ⟨v₀, _, _, _, _, _, _, _, b, -, ld, -⟩
    · obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a'; rfl
    · exact (a.ne_led A b.2.2.2.2.2.2.2 ld).elim
  · obtain ⟨_, mc, rfl⟩ := List.mem_map.1 u; exact ⟨rfl, o, rfl, bt (List.ne_nil_of_mem mc), a.1 ▸ a⟩
  · by_cases c : (v, j) = (o.x.th, i)
    · cases c; exact .inr ⟨o, a, (Option.some.inj ((lookup_at (L := w.B.said)).symm.trans u)).symm⟩
    · exact .inl ((lookup_ne c).symm.trans u)
variable (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (ran : Ran w.S.log o.t o.x.rid) (cp : Caps w.S.log)
include hG sd h A a ran cp
/-- The books after the deal of a batch. -/
theorem dealt_batch' (bt : isBatch o.t) : ∃ roots dealt bs d z used,
    let w' := w.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z (w.u.sown ++ (places o.t i).map fun _ => (o.x, seeds w.g o.x)) used
    w'.Inv m ∧ w'.Known o ∧ ∀ (c : Seat G) k l, Follows i o c → c.proc.th = o.x.th →
      acts w.g (dealing i c) (shell w.B k l) w.σ = .pure ((.deal (w.msg o []) ((places o.t i).map fun n => base w.g (.bindSeed (seeds w.g o.x n) o.x.nonce (G.point i) n))
        ((partners o.t i).map fun j => base w.g (.bindKey (rk w.g w.K i o.ring o.x.rid j) o.x.rid (nums none ∅ (pairOf i j).1 (pairOf i j).2))), shell w'.B k l), d, z, w'.u, used) := by
  have hp : i ∈ o.t.parties := Core.everyone_batch bt ▸ a.2.2.2.1
  obtain ⟨roots, d₁, z₁, root, rt, h₁, e₁⟩ := inv_rooted hG h A a hp ran cp
  obtain ⟨dealt, bs, d, z, used, dl, h₂, e₂⟩ := inv_replied (w := w.richer roots _ _ _ d₁ z₁ _ _) hG sd h₁ A a hp rt
  rw [dealt_batch bt] at dl
  obtain rfl := a.1
  have hi := a.2.1
  refine ⟨roots, dealt, bs, d, z, used, inv_said (w := w.richer roots dealt bs _ d z _ used) h₂ A a fun _ => bt,
    ⟨fun _ => by rw [show dealt.lookup (o.x.rid, o.x.i) = _ from dl]; rfl, fun _ u => ?_⟩, fun c k l ⟨s₁, s₂, s₃⟩ s₄ => ?_⟩
  · have : (0 : Fin 64) ∈ places o.t o.x.i := by
      have ok := a.2.2.1
      rw [places, if_pos u]
      obtain ⟨S, key, K, e⟩ := Both.batch_iff.1 bt
      rw [e] at ok ⊢
      have := ok.2.2.2.1
      exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (show 0 < K.attempts + _ by omega)⟩
    rw [List.lookup_append, Option.isSome_or, Bool.or_eq_true]
    refine .inr ?_
    cases v : places o.t o.x.i with
    | nil => rw [v] at this; cases this
    | cons => simp
  have r : c.proc.rid = o.x.rid := by rw [← s₂]; rfl
  have sh := h.static.shown
  have nw : o.ring.new = ∅ := a.new.trans (by obtain ⟨_, _, _, e⟩ := Both.batch_iff.1 bt; rw [e]; rfl)
  have key {j σ} (hj : j ∈ G.corrupt) : rights w.g (({ shell w.B k l with roots := roots } : Books W).runKey o.x.i c.ring j c.proc.rid) σ = .pure (rk w.g w.K o.x.i o.ring o.x.rid j, σ) := by
    refine (rights_runKey (b := { shell w.B k l with roots := roots }) (K := w.K) sh hj _).trans ?_
    rw [s₃, r, nw, rising_empty (h' := none), rk, OnBytes.Core.runKey, if_pos (.inr hj), First.keysOf_pair]; rfl
  unfold dealing
  refine (acts_then _ (e₁ (shell w.B k l) c.proc rfl r s₁)).trans ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _
    (rights_each (v := fun j => if isBatch o.t ∧ j ∈ G.corrupt then some (streams w.g w.K o j) else none) fun j => ?_))).trans
    ((acts_then _ (e₂ { shell w.B k l with roots := roots } c.proc rfl rfl rfl s₂)).trans ((acts_then _ (acts_get ..)).trans ?_))))
  · by_cases hj : j ∈ G.corrupt
    · rw [if_pos hj, if_pos ⟨bt, hj⟩, streams_batch bt]
      exact (rights_then _ (key hj)).trans ((rights_then _ (rights_ask ..)).trans ((rights_then _ (rights_ask ..)).trans (rights_pure ..)))
    · rw [if_neg hj, if_neg fun u => hj u.2]; exact rights_pure ..
  rw [s₂, s₁]
  refine (acts_then _ (acts_lifts _ _ (rights_binds _ (inv_free h A a)))).trans ((acts_then _ (acts_mapM
    (v := fun j => base w.g (.bindKey (rk w.g w.K o.x.i o.ring o.x.rid j) o.x.rid (nums none ∅ (pairOf o.x.i j).1 (pairOf o.x.i j).2))) _ _ fun j _ => ?_)).trans ((acts_then _ (acts_modify ..)).trans ?_))
  · split_ifs with hj
    · exact (rights_then _ (key hj)).trans (r ▸ rights_ask ..)
    · rw [r, rk, OnBytes.Core.runKey, if_neg (by simp [hi, hj])]; exact rights_bindKey (shut_pair hi hj)
  · simp only [r, s₄, show dealt.lookup (o.x.rid, o.x.i) = _ from dl, Option.getD_some]; exact acts_pure ..
/-- The books after the deal of a key run. -/
theorem dealt_key' (kb : ¬ isBatch o.t) : ∃ roots dealt bs d z used,
    let w' := w.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z w.u.sown used
    w'.Inv m ∧ w'.Known o ∧ ∀ (c : Proc G) k l, c.t = o.t → c.sown i = o.x → c.th = o.x.th →
      acts w.g (greeting i c (bodyOf (opened (shift w.g w.K o) o.t i).1.1)) (shell w.B k l) w.σ = .pure ((.deal (w.msg o []) [] [], shell w'.B k l), d, z, w'.u, used) := by
  obtain rfl := a.1
  have ms : w.msg o [] = { deal := (dealtAt W w.g w.K o).deal + (bodyOf (opened (shift w.g w.K o) o.t o.x.i).1.1).deal } := by
    rw [Both.msg, msgAt, First.run_nil a.2.2.1 a.mem, streams_key kb, deal_add kb, dealt_nil kb]
  have tail {b : Books W} {σ} (c : Proc G) (r : c.rid = o.x.rid) (s : c.th = o.x.th) (e : ((b.dealt.lookup (o.x.rid, o.x.i)).getD {}).deal = (dealtAt W w.g w.K o).deal) :
      acts w.g (do
        let y : Message G := { deal := (((← get).dealt.lookup (c.rid, o.x.i)).getD {}).deal + (bodyOf (opened (shift w.g w.K o) o.t o.x.i).1.1).deal }
        modify fun b => { b with said := ((c.th, o.x.i), y) :: b.said }
        pure (.deal y [] []) : Act W (Word G)) b σ = .pure ((.deal (w.msg o []) [] [], { b with said := ((o.x.th, o.x.i), w.msg o []) :: b.said }), σ) := by
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_modify ..)).trans ?_)
    rw [r, s, e, ← ms]; exact acts_pure ..
  by_cases hp : o.x.i ∈ o.t.parties
  · obtain ⟨roots, d₁, z₁, root, rt, h₁, e₁⟩ := inv_rooted hG h A a hp ran cp
    obtain ⟨dealt, bs, d, z, used, dl, h₂, e₂⟩ := inv_replied (w := w.richer roots _ _ _ d₁ z₁ _ _) hG sd h₁ A a hp rt
    have := inv_said (w := w.richer roots dealt bs _ d z _ used) (l := []) h₂ A a nofun
    rw [List.map_nil, List.append_nil] at this
    refine ⟨roots, dealt, bs, d, z, used, this, ⟨fun _ => by rw [show dealt.lookup (o.x.rid, o.x.i) = _ from dl]; rfl, fun b => (kb b).elim⟩, fun c k l s₁ s₂ s₃ => ?_⟩
    have r : c.rid = o.x.rid := by rw [← s₂]; rfl
    have e₃ := e₂ { shell w.B k l with roots := roots } c rfl rfl rfl s₂
    simp only [kb, Bool.false_eq_true, false_and, if_false] at e₃
    unfold greeting
    rw [if_pos (s₁ ▸ hp)]
    exact (acts_then _ (e₁ (shell w.B k l) c rfl r s₁)).trans ((acts_then _ e₃).trans (tail c r s₃ (by rw [show dealt.lookup (o.x.rid, o.x.i) = _ from dl]; rfl)))
  · have := inv_said (l := []) (h.mono (Nat.le_succ m)) A a nofun
    rw [List.map_nil, List.append_nil] at this
    refine ⟨_, _, _, _, _, _, this, ⟨fun u => (hp u).elim, fun b => (kb b).elim⟩, fun c k l s₁ s₂ s₃ => ?_⟩
    have r : c.rid = o.x.rid := by rw [← s₂]; rfl
    unfold greeting
    rw [if_neg (s₁ ▸ hp)]
    refine tail (b := shell w.B k l) c r s₃ ?_
    rcases e : w.B.dealt.lookup (o.x.rid, o.x.i) with _ | y
    · rw [dealt_nil kb, deal_new kb hp]; rfl
    · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [e]; rfl))
      obtain ⟨o', root', v, H, -, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ eq
      cases e.symm.trans a₅
      rw [dealt_congr (a₃.rid A a a₄).1 a₃.1 a₄ fun b => (kb b).elim]; rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.First
