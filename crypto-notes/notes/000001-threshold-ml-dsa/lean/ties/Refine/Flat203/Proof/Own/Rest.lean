import Refine.Flat203.Proof.Own.Check
import Refine.Flat203.Proof.Own.Parse
import Refine.Flat203.Proof.Own.Opening
import Refine.Flat203.Proof.Own.Clear
import Refine.Flat203.Proof.Own.HalfLeaves
import Refine.Flat203.Proof.Same.Linked
import Refine.Flat203.Proof.Same.OpeningSums
import Refine.Flat203.Proof.Same.Sides
/-! # The whole and the half form against their listings -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat3 (Sys Srt Val Dig)
open Aggregate.Flat (cat Digested)
variable [X : Ext] {g : Cell Srt → Val} {κ : Fin 8 → Word} {hr : RoundsBy X.sha512 roundLabel κ g}
  {ht : ∀ t, t ≠ 0 → TreeBy X.sha512 treeLabel κ g t} {tr : Reader} {s : St (ctx hr ht)} {m : Prop}
  {R : Type} (rn : run.Runner R) (u : R) {st : statement.held.Statement} {S : Digested} {form : pins.Form} {b : ℕ} {y : Sys}

theorem opened_over (hst : StIs st true S) (hp : SysIs st.pin form b y) (hm : (b, y) ∈ systemsOf form)
    (h : Rep (ctx hr ht) 0 wE tr s m) (root : Array U64 6#usize) (cl : alloc.vec.Vec claims.Claim) {n : ℕ}
    {cs : ℕ → Refine.Flat203.Claim L} (hf : form = .Whole ∧ n = 1 ∨ form = .Half ∧ n = 2)
    (hcl : cl.length = n ∧ ∀ t (ht : t < cl.val.length), OpenClaimIs (layoutOf y form) cl.val[t] (cs t)) :
    (do
      let i ← st.slots
      let (r1, tr2) ← opening.verify rn tr st.pin i root cl.deref u
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ => transcript.whole.Reader.finish tr2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Refusal) residual)
      ⦃ o => Agrees Over m (fun _ _ => True) o () ((Refine.Flat203.opening g (tapeThree g) (layoutOf y form) S.slots y.rate y.queries
        y.levels y.pow (fn root) n cs >>= fun _ => finished) s) ⦄ := by
  obtain ⟨-, k2, k3⟩ := systems_fit form _ hm
  have ev : cl.deref.val = cl.val := by simp [alloc.vec.Vec.deref]
  refine WP.spec_bind hst.slots_spec fun i hi => ?_
  have hs := hst.pin.slots
  have := opening_verify_spec rn u h st.pin i root cl.deref (cs := cs) (hp.layout hm) hp.schedule (by rw [hp.rate, hp.queries]; exact k2) k3
    (by rw [hi, hst.pin.n]; exact ⟨hs.1.trans (Nat.le_add_right _ _), hs.2⟩) (by rw [hp.n]; cases form <;> rfl) (hp.kind ▸ hf)
    (by simpa only [Slice.length, ev] using hcl)
  rw [tape_three, hi, hp.rate, hp.queries] at this
  refine seq_over (by_parts this) ?_ (by simp [branch_err, residual_err])
  intro _ tr _ s m _ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact finish_over h

theorem rest_whole (hX : Files X) (hst : StIs st true S) (hp : SysIs st.pin .Whole b y) (hm : (b, y) ∈ systemsOf .Whole) (hn : S.n = y.n)
    {root sample} {lk : link.held.Link} {f x l} (h : Rep (ctx hr ht) (room S.n) 200 tr s m)
    (hf : FirstIs S.n 13 (root, sample) f) (hl : LinkIs lk true S x l) : held.level3.rest rn tr st root lk.bits sample u ⦃ r =>
      Agrees Over m (fun _ _ => True) r () (restWhole g y S f (l.planes S.r S.high) s) ⦄ := by
  have h10 := hst.pin.small
  have := linked_verify_spec (a := 0) hX hst (l₀ := l.planes S.r S.high) ⟨_, _, hl.2.2.1, rfl⟩ (sample := some sample)
    (y := some (cat S.n f.2.1 f.2.2.1, f.2.2.2)) ⟨hf.2.1.congr fun i hi => (if_pos hi).symm,
      hf.2.2.1.congr fun i _ => by simp [drop, cat], hf.2.2.2⟩ (by rwa [Nat.zero_add]) (by simp only [wE, nw, afterSub]; omega)
  rw [tape_three] at this
  unfold held.level3.rest held.level3.claims restWhole
  simp only [hp.kind, bind_assoc_eq]
  refine seq_over (by_parts this) ?_ (by simp [branch_err, residual_err])
  intro v tr o s m ⟨c1, c2, ⟨bits, c3, c4⟩, c5⟩ h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc_eq]
  step as ⟨one, e⟩
  rw [← hf.1]
  refine opened_over rn u hst hp hm (h.mono le_rfl (by decide)) root one (.inl ⟨rfl, rfl⟩) ⟨by simp [e], fun t ht => ?_⟩
  have : one.val[t] = v := by simp [e]
  rw [this]
  rw [hn] at c1
  refine ⟨c1, c2, c5, ?_⟩
  rw [c3]
  exact ⟨_, c4, fun _ _ => rfl⟩

theorem rest_half {H : Aggregate.Half.Data} (hst : StIs st true H.toDigested) (hp : SysIs st.pin .Half b y)
    (hm : (b, y) ∈ systemsOf .Half) (hn : H.n = y.n) {root sample} {lk : link.held.Link} {f x l}
    (h : Rep (ctx hr ht) 0 200 tr s m) (hf : FirstIs H.n 10 (root, sample) f) (hl : LinkIs lk true H.toDigested x l) :
    held.level3.rest rn tr st root lk.bits sample u ⦃ r => Agrees Over m (fun _ _ => True) r () (restHalf g y H f l s) ⦄ := by
  have k1 := hl.2.2.1
  have k2 := hf.2
  rw [BitsIs, hn] at k1
  rw [hn] at k2
  unfold held.level3.rest held.level3.claims restHalf
  simp only [hp.kind, bind_assoc_eq]
  refine WP.spec_bind (half_claims_spec (y := layoutOf y .Half) lk.bits sample k1 k2) fun v hv => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [← hf.1]
  exact opened_over rn u hst hp hm (h.mono le_rfl (by decide)) root v (.inr ⟨rfl, rfl⟩) hv

variable (hr ht) {proof : Slice U64} {known : List Word} (hw : st.words ⦃ v => wds v.val = known ⦄)
  (hκ : κ = eight X.sha512 (keyBytes keyLabel (byte st.pin.byte) known))
  (h3 : known.length + proof.length + 1000 ≤ Aggregate.Reader.Nw)
include hr ht hw hκ h3
theorem whole_check (hX : Files X) (hst : StIs st true S) (hp : SysIs st.pin .Whole b y) (hm : (b, y) ∈ systemsOf .Whole)
    (hn : S.n = y.n) (w0 : st.w1.length = 0) : held.level3.check rn st proof u ⦃ r =>
      let p := (checkWhole g y S).Passes ⟨⟨byte st.pin.byte, none, 0, known⟩, 0, wds proof.val⟩
      match r with | .Ok _ => p | .Err _ => ¬ p ⦄ := by
  have h10 := hst.pin.small
  refine WP.spec_mono (check_of (hr := hr) (ht := ht) (a := room S.n) rn u hst hp proof (wb := 13#usize) ⟨rfl, by decide⟩ hw hκ
    (by simp only [room, nw]; omega) (P := True) (rest := fun f l => restWhole g y S f (l.planes S.r S.high))
    (T := WholeTests A B true S)
    (fun pts z hz => WP.spec_mono (sides_whole_spec rn st pts u hst hp.kind w0 hz) fun _ ⟨_, e, hs⟩ => e ▸ ⟨trivial, hs⟩)
    (fun tr s m root sample lk f z l a1 a2 a3 => rest_whole rn u hX hst hp hm hn a1 a2 a3)
    (fun pts lk sd z l a1 a2 a3 => whole_leaves_spec rn u hst.pin hp.kind hst.slots_spec a1 a2 a3)) fun r h => ?_
  have := Code.Agrees.over h
  cases r with
  | Ok _ => exact ((listing_iff _).1 this).2
  | Err _ => exact fun p => this ((listing_iff _).2 ⟨trivial, p⟩)
theorem half_check {H : Aggregate.Half.Data} (hst : StIs st true H.toDigested) (hp : SysIs st.pin .Half b y)
    (hm : (b, y) ∈ systemsOf .Half) (hn : H.n = y.n) (hc : ClearIs st H) : held.level3.check rn st proof u ⦃ r =>
      let p := Balls st H.s ∧ (checkHalf g y H).Passes ⟨⟨byte st.pin.byte, none, 0, known⟩, 0, wds proof.val⟩
      match r with | .Ok _ => p | .Err _ => ¬ p ⦄ := by
  refine WP.spec_mono (check_of (hr := hr) (ht := ht) (a := 0) rn u hst hp proof (wb := 10#usize) ⟨rfl, by decide⟩ hw hκ
    (by omega) (P := Balls st H.s) (rest := restHalf g y H) (T := HalfTests H)
    (fun pts z hz => sides_half_spec rn st pts u hst hp.kind hc hz)
    (fun tr s m root sample lk f z l a1 a2 a3 => rest_half rn u hst hp hm hn a1 a2 a3)
    (fun pts lk sd z l a1 a2 a3 => half_leaves_spec rn u hst.pin hp.kind hst.slots_spec a1 a2 a3)) fun r h => ?_
  have := Code.Agrees.over h
  cases r with
  | Ok _ => exact (listing_iff _).1 this
  | Err _ => exact fun p => this ((listing_iff _).2 p)
omit X hr ht hw hκ h3 in
/-- The half form reads no message representative. -/
theorem checkHalf_mu (H : Aggregate.Half.Data) (mu) : checkHalf g y { H with mu := mu } = checkHalf g y H := rfl

end Refine.Flat203.Code
