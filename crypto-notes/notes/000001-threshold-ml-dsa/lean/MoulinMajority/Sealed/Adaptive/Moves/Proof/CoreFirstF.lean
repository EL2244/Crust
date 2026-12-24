import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFirstE
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open Both
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_at lookup_ne lookup_mem)
variable {w : Both W} {m : ℕ} {g : Fix G} {i : Party G} {o : Origin G} {d : Dict G} {z : GameState G} {used : Used G}

theorem rights_binds {x : Sown G} (l : List (Fin 64)) {u : Shelf G} (free : u.Free x) (up' : x.i ∉ u.fallen) :
    rights g (l.mapM fun c => aid (.bindSeed x c)) (d, z, u, used) = .pure (l.map fun c => base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c),
      d, z, { u with sown := u.sown ++ l.map fun _ => (x, seeds g x) }, used) := by
  induction l generalizing u with
  | nil => simp only [List.map_nil, List.append_nil]; exact rights_pure ..
  | cons c l ih =>
    have one : rights g (aid (.bindSeed x c)) (d, z, u, used) =
        .pure (base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c), d, z, { u with sown := u.sown ++ [(x, seeds g x)] }, used) := by
      rw [rights_aid, Aid.under, if_neg (by simpa using ⟨free, up'⟩)]; exact PMF.pure_map ..
    rw [List.mapM_cons, rights_then _ one, rights_then _ (ih (u := { u with sown := u.sown ++ [(x, seeds g x)] }) (fun y m e =>
      (List.mem_append.1 m).elim (free y · e) fun m => by rw [List.mem_singleton.1 m]) up')]
    simp only [List.append_assoc, List.map_cons, List.singleton_append]; exact rights_pure ..
theorem rights_bindKey {rid q} {u : Shelf G} (h : u.Listed rid q) :
    rights g (aid (.bindKey rid q)) (d, z, u, used) = .pure (base g (.bindKey (cellAt g (.key rid q)) rid (nums none ∅ q.1 q.2)), d, z, u, used) := by
  rw [rights_aid, Aid.under, if_neg (by simpa using h)]; exact PMF.pure_map ..
theorem inv_free (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) : w.u.Free o.x := fun y my e => by
  obtain ⟨-, κ, o', eo, -, a'⟩ := h.static.sown y my
  obtain ⟨κ', -, td⟩ := a.2.2.2.2.1
  rw [← eo] at a' e ⊢
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact (a'.same A ((Prod.mk.inj e₂).2 ▸ td) e₁).2.1
/-- The message of round 2 is open, and the seeds are known. -/
theorem inv_said (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) {l : List (Fin 64)} (bt : l ≠ [] → isBatch o.t) :
    (w.richer w.B.roots w.B.dealt w.B.base (((o.x.th, i), w.msg o []) :: w.B.said) w.d w.z { w.u with sown := w.u.sown ++ l.map fun _ => (o.x, seeds w.g o.x) } w.used).Inv m := by
  refine h.more A (.refl _) (.refl _) (.cons fun y u => ?_) (fun y c u => by rw [List.lookup_append, u]; rfl) ⟨h.static.stock.1, h.static.stock.2, h.static.stock.3⟩ rfl
    (List.Subset.refl _) h.static.tidy h.static.room h.static.caps (fun y u => (List.mem_append.1 u).elim (h.static.sown y) fun u => ?_) (fun _ => .inl) (fun v j y u => ?_)
    (fun _ _ _ => ⟨fun _ _ _ => id, fun _ _ => id⟩) (fun _ _ _ => .inl) h.runs.dealt h.runs.roots h.runs.sids h.runs.once h.runs.unlisted h.runs.single
  · rcases h.tags.true _ _ _ a.2.1 u with ⟨o', H, a', -, -, rfl, -⟩ | ⟨v₀, _, _, _, _, _, _, _, b, -, ld, -⟩
    · obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a'; rfl
    · exact (a.ne_led A b.2.2.2.2.2.2.2 ld).elim
  · obtain ⟨_, mc, rfl⟩ := List.mem_map.1 u
    obtain ⟨κ, -, td⟩ := a.2.2.2.2.1
    exact ⟨rfl, κ, o, rfl, bt (List.ne_nil_of_mem mc), td⟩
  · by_cases c : (v, j) = (o.x.th, i)
    · cases c; exact .inr ⟨o, a, (Option.some.inj ((lookup_at (L := w.B.said)).symm.trans u)).symm⟩
    · exact .inl ((lookup_ne c).symm.trans u)
/-- Under a run key of a batch no stream of a key run was set. -/
theorem stream_base (h : w.Inv m) (A : w.s.seen.Apart) (cl : w.s.Clean) (a : w.At i o o.x.th []) (bt : isBatch o.t) (j n) :
    streamAt w.g w.s.toChest (rk w.g w.K o.x.i o.ring o.x.rid j) n = base w.g (.streams (rk w.g w.K o.x.i o.ring o.x.rid j) n) := by
  have f := (a.2.2.2.2.2 j).2; rw [if_pos bt] at f
  have k := a.kind.1; rw [bt] at k
  rw [streamAt, List.lookup_eq_none_iff.2 fun v m => bne_iff_ne.2 fun q => ?_]; · rfl
  obtain ⟨r, mr, kr⟩ := h.names.flows v m
  cases cl _ mr _ f.2.2 (by rw [← q]; exact rk_eq (g := w.g))
  exact Bool.noConfusion (k.unique A kr)
variable (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (ran : Ran w.S.log o.t o.x.rid)
include hG h A a ran
/-- The books after the deal of a batch. -/
theorem dealt_batch' (cl : w.s.Clean) (bt : isBatch o.t) : ∃ roots dealt bs d z u used,
    let w' := w.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z u used
    w'.Inv m ∧ w'.Known o ∧ ∀ (c : Seat G) k l, Follows i o c → c.proc.th = o.x.th →
      acts w.g (dealing i c) (shell w.B k l) w.σ = .pure ((.deal (w.msg o []) ((places o.t i).map fun n => base w.g (.bindSeed (seeds w.g o.x n) o.x.nonce (G.point i) n))
        ((partners o.t i).map fun j => base w.g (.bindKey (rk w.g w.K i o.ring o.x.rid j) o.x.rid (nums none ∅ (pairOf i j).1 (pairOf i j).2))), shell w'.B k l), d, z, u, used) := by
  have hp : i ∈ o.t.parties := Core.everyone_batch bt ▸ a.2.2.2.1
  obtain ⟨roots, d₁, z₁, u, dealt, bs, d, z, used, sw, dl, h₂, rt, e₁⟩ := inv_dealt hG h A a hp ran
  rw [dealt_batch bt] at dl
  obtain rfl := a.1
  have hi := a.2.1
  refine ⟨roots, dealt, bs, d, z, _, used, inv_said (w := w.richer roots dealt bs _ d z u used) (l := places o.t o.x.i) h₂ A a fun _ => bt,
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
  have st : Stocked (narrow w.g) w.s.names w.s.vault.fallen u := h₂.static.stock
  have key {j d z used} {u : Shelf G} (st : Stocked (narrow w.g) w.s.names w.s.vault.fallen u) (hj : j ∈ G.corrupt) :
      rights w.g (({ shell w.B k l with roots := roots } : Books W).runKey o.x.i c.ring j c.proc.rid) (d, z, u, used) = .pure (rk w.g w.K o.x.i o.ring o.x.rid j, d, z, u, used) := by
    rw [s₃, r, rk_eq, Books.runKey, if_pos (.inr hj)]
    exact h.static.fits.runKey h.names.unlocked (b := { shell w.B k l with roots := roots }) h.static.chest (a.2.2.2.2.2 j).1 (opened_iff.2 (.inr ((h.static.fallen j).2 hj))) st ..
  have str {j n σ} : rights w.g (({ shell w.B k l with roots := roots } : Books W).ask (.streams (rk w.g w.K o.x.i o.ring o.x.rid j) n)) σ =
      .pure (base w.g (.streams (rk w.g w.K o.x.i o.ring o.x.rid j) n), σ) := by
    rw [← stream_base h A cl a bt, ← h.static.chest]; exact rights_stream ..
  obtain ⟨e₂, e₃⟩ := e₁ (shell w.B k l) c.proc rfl rfl rfl s₁ s₂
  unfold dealing
  refine (acts_then _ e₂).trans ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _
    (rights_each (v := fun j => if j ∈ G.corrupt then some (ground w o j) else none) fun j => ?_))).trans ((acts_then _ e₃).trans ((acts_then _ (acts_get ..)).trans ?_))))
  · by_cases hj : j ∈ G.corrupt
    · rw [if_pos hj, if_pos hj, ground, if_pos bt, streams_batch bt]
      exact (rights_then _ (key st hj)).trans ((rights_then _ str).trans ((rights_then _ str).trans (rights_pure ..)))
    · rw [if_neg hj, if_neg hj]; exact rights_pure ..
  rw [s₂, s₁]
  refine (acts_then _ (acts_lifts _ _ (rights_binds _ (inv_free (w := w.richer roots dealt bs _ d z u used) h₂ A a) fun v => hi ((h.static.fallen _).1 (st.fallen ▸ v))))).trans
    ((acts_then _ (acts_mapM (v := fun j => base w.g (.bindKey (rk w.g w.K o.x.i o.ring o.x.rid j) o.x.rid (nums none ∅ (pairOf o.x.i j).1 (pairOf o.x.i j).2))) _ _ fun j mj => ?_)).trans
      ((acts_then _ (acts_modify ..)).trans ?_))
  · split_ifs with hj
    · refine (rights_then _ (key ?_ hj)).trans ?_
      exacts [⟨st.1, st.2, st.3⟩, by rw [r]; exact rights_base ..]
    · obtain ⟨⟨t, root⟩, x⟩ := Option.isSome_iff_exists.1 rt
      cases root_task (w := w.richer roots dealt bs _ d z u used) h₂ A a x
      obtain ⟨S, l₁, -, l₂⟩ := (h₂.runs.roots _ _ _ x).2.2.2.2.2.2
      have mi := l₂ (mem_sdiff.2 ⟨a.mem, hi⟩)
      have mj := l₂ (mem_sdiff.2 ⟨(Core.everyone_batch bt).symm ▸ (OnBytes.Core.mem_others.1 (List.mem_filter.1 mj).1).1, hj⟩)
      rw [r, rk_key h A a bt hj]
      refine rights_bindKey ⟨S, l₁, ?_⟩
      rcases le_total o.x.i j with v | v <;> simp only [pairOf, v, min_eq_left, min_eq_right, max_eq_left, max_eq_right, mi, mj, and_self]
  · simp only [r, s₄, show dealt.lookup (o.x.rid, o.x.i) = _ from dl, Option.getD_some]; exact acts_pure ..
/-- The books after the deal of a key run. -/
theorem dealt_key' (kb : ¬ isBatch o.t) : ∃ roots dealt bs d z u used,
    let w' := w.richer roots dealt bs (((o.x.th, i), w.msg o []) :: w.B.said) d z u used
    w'.Inv m ∧ w'.Known o ∧ ∀ (c : Proc G) k l, c.t = o.t → c.sown i = o.x → c.th = o.x.th →
      acts w.g (greeting i c (bodyOf (opened (shift w.K o) o.t i).1.1)) (shell w.B k l) w.σ = .pure ((.deal (w.msg o []) [] [], shell w'.B k l), d, z, u, used) := by
  obtain rfl := a.1
  have ms : w.msg o [] = { deal := (dealtAt W w.g w.K o).deal + (bodyOf (opened (shift w.K o) o.t o.x.i).1.1).deal } := by
    rw [Both.msg, msgAt, First.run_nil a.2.2.1 a.mem, streams_key kb, deal_add kb, dealt_nil kb]
  have tail {b : Books W} {σ} (c : Proc G) (r : c.rid = o.x.rid) (s : c.th = o.x.th) (e : ((b.dealt.lookup (o.x.rid, o.x.i)).getD {}).deal = (dealtAt W w.g w.K o).deal) :
      acts w.g (do
        let y : Message G := { deal := (((← get).dealt.lookup (c.rid, o.x.i)).getD {}).deal + (bodyOf (opened (shift w.K o) o.t o.x.i).1.1).deal }
        modify fun b => { b with said := ((c.th, o.x.i), y) :: b.said }
        pure (.deal y [] []) : Work W (Word G)) b σ = .pure ((.deal (w.msg o []) [] [], { b with said := ((o.x.th, o.x.i), w.msg o []) :: b.said }), σ) := by
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_modify ..)).trans ?_)
    rw [r, s, e, ← ms]; exact acts_pure ..
  by_cases hp : o.x.i ∈ o.t.parties
  · obtain ⟨roots, d₁, z₁, u, dealt, bs, d, z, used, sw, dl, h₂, -, e₁⟩ := inv_dealt hG h A a hp ran
    have := inv_said (w := w.richer roots dealt bs _ d z u used) (l := []) h₂ A a nofun
    rw [List.map_nil, List.append_nil] at this
    refine ⟨roots, dealt, bs, d, z, u, used, this, ⟨fun _ => by rw [show dealt.lookup (o.x.rid, o.x.i) = _ from dl]; rfl, fun b => (kb b).elim⟩, fun c k l s₁ s₂ s₃ => ?_⟩
    have r : c.rid = o.x.rid := by rw [← s₂]; rfl
    obtain ⟨e₂, e₃⟩ := e₁ (shell w.B k l) c rfl rfl rfl s₁ s₂
    have nm : ({ shell w.B k l with roots := roots } : Books W).early c.rid o.x.i = fun j => if j ∈ G.corrupt then some (ground w o j) else none := funext fun j => by
      unfold Books.early; split_ifs with hj
      · have op := opened_iff (a := o.x.i).2 (.inr ((h.static.fallen j).2 hj))
        rw [ground, if_neg kb, r]
        exact congrArg some (Prod.ext ((h.names.refs ..).trans (if_pos op)) ((h.names.refs ..).trans (if_pos (pair_comm o.x.i j ▸ op))))
      · rfl
    unfold greeting
    rw [if_pos (s₁ ▸ hp)]
    refine (acts_then _ e₂).trans ((acts_then _ (acts_get ..)).trans ?_)
    rw [nm]
    exact (acts_then _ e₃).trans (tail c r s₃ (by rw [show dealt.lookup (o.x.rid, o.x.i) = _ from dl]; rfl))
  · have := inv_said (l := []) (h.mono (Nat.le_succ m)) A a nofun
    rw [List.map_nil, List.append_nil] at this
    refine ⟨_, _, _, _, _, _, _, this, ⟨fun u => (hp u).elim, fun b => (kb b).elim⟩, fun c k l s₁ s₂ s₃ => ?_⟩
    have r : c.rid = o.x.rid := by rw [← s₂]; rfl
    unfold greeting
    rw [if_neg (s₁ ▸ hp)]
    refine tail (b := shell w.B k l) c r s₃ ?_
    rcases e : w.B.dealt.lookup (o.x.rid, o.x.i) with _ | y
    · rw [dealt_nil kb, deal_new kb hp]; rfl
    · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [e]; rfl))
      obtain ⟨o', root', v, H, -, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ a.2.1 eq
      cases e.symm.trans a₅
      rw [dealt_congr (a₃.rid A a a₄).1 a₃.1 a₄ fun b => (kb b).elim]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.First
