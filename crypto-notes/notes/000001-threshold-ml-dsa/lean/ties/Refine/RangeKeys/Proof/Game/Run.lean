import Refine.RangeKeys.Proof.Game.Plan
import Refine.RangeKeys.Proof.Dealings
import Refine.RangeKeys.Proof.Decisions
import Refine.Nilas.Proof.Game.Plan
/-! # A call of the crate is a step of the specification -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

open Refine.Nilas.Code (value_ok)

theorem onward_next {α β : Type} {g : Group} (f : α → Proc) (rd : α → β) (f' : β → Local) (I : α → Prop)
    (h1 : ∀ a, (f a).read = f' (rd a)) (h2 : ∀ a, I a → ProcGood g (f a))
    {r : Result (core.result.Result (α × alloc.vec.Vec U8) range_keys.Abort)} {s : Except range_keys.Abort (β × Bytes)}
    (h : r ⦃ y => Moves id rd I y s ⦄) :
    ∃ p', onward f r = some (p', (next f' s).2) ∧ p'.read = (next f' s).1 ∧ ProcGood g p' := by
  obtain ⟨y, e, h⟩ := spec_imp_exists h
  rw [onward, value_ok e]
  cases y with
  | Ok y => obtain ⟨rfl, hI⟩ := h; exact ⟨f y.1, rfl, h1 _, h2 _ hI⟩
  | Err k => obtain rfl : s = _ := h; exact ⟨.gone, rfl, rfl, trivial⟩
theorem signing_stays {g : Group} {p : Step Bytes} {x : signer.Signer} (hx : bytes x.session.group.val = g.mark)
    (hs : (p (signerOf x)).2.session = (signerOf x).session)
    {r : Result (core.result.Result (alloc.vec.Vec U8) range_keys.Abort × signer.Signer)} (h : r ⦃ u y => Does g p x u y ⦄) :
    ∃ p', Code.signing r = some (p', (stays p (signerOf x)).2) ∧ p'.read = (stays p (signerOf x)).1 ∧ ProcGood g p' := by
  obtain ⟨⟨u, y⟩, e, h1, h2, h3⟩ := spec_imp_exists h
  have hy : bytes y.session.group.val = g.mark := (congrArg (·.session.group) h2).trans ((congrArg (·.group) hs).trans hx)
  refine ⟨.signer y, ?_, congrArg Local.signer h2, h3 hy, hy⟩
  rw [Code.signing, value_ok e, stays]
  cases u with
  | Ok v => rw [h1.1]; rfl
  | Err k => rw [show (p (signerOf x)).1 = _ from h1]; rfl
section Sessions
variable {O : Oracles} {g : Group} (x : Signer)
theorem echo_session (req u ctx M) : (echo O g req u ctx M x).2.session = x.session := by
  unfold echo; dsimp only; split
  · rfl
  · split_ifs <;> rfl
theorem hold_session (v tags) : (hold O g v tags x).2.session = x.session := by
  unfold hold; split <;> try rfl
  split <;> rfl
theorem charge_session (v ops) : (charge O g v ops x).2.session = x.session := by
  unfold charge; dsimp only; split_ifs <;> rfl
theorem open_eq (req : Bytes) : «open» O g req x = match x.session.on g, index req with
    | .error k, _ | .ok _, .error k => (.error k, x)
    | .ok _, .ok v => match hold O g v (req.drop 4) x with
      | (.error k, y) => (.error k, y)
      | (.ok _, y) => (.ok (pack y.nonces[v]!.openings), y) := by
  have bind_eq : ∀ {α β : Type} (p : Step α) (k : α → Step β) (x : Signer), (p >>= k) x =
      match p x with | (.error e, y) => (.error e, y) | (.ok a, y) => k a y := fun p k x => by
    show StateT.bind p (ExceptT.bindCont k) x = _
    unfold StateT.bind
    rcases p x with ⟨_ | _, y⟩ <;> rfl
  have get_eq : ∀ x : Signer, (get : Step Signer) x = (.ok x, x) := fun _ => rfl
  cases e1 : x.session.on g <;> cases e2 : index req <;> simp only [«open», bind_eq, get_eq, need, e1, e2]
  rcases hold O g _ _ x with ⟨_ | _, y⟩ <;> rfl
theorem open_session (req) : («open» O g req x).2.session = x.session := by
  rw [open_eq]; split <;> try rfl
  have := hold_session (O := O) (g := g) x ‹_› (req.drop 4)
  split <;> (rename_i e; rw [e] at this; exact this)
theorem answer_session (req) : (answer O g req x).2.session = x.session := by
  rw [answer_eq]; split <;> try rfl
  dsimp only
  split
  · rfl
  rename_i v _ _ _
  have h1 := hold_session (O := O) (g := g) x v (req.drop (5 + 51 * (g.f + 1)))
  split <;> (rename_i y e; rw [e] at h1)
  · exact h1
  have h2 : (if y.nonces[v]!.stage = .Held then charge O g v (cut req 5 (5 + 51 * (g.f + 1) - 5)) y else (.ok (), y)).2.session =
      y.session := by split; exact charge_session ..; rfl
  split <;> (rename_i e; rw [e] at h2; exact h2.trans h1)
end Sessions

theorem run_step {X : Ext} {O : Oracles} {g : Group} (U : Under X O grp g) {p : Proc} (hp : ProcGood g p) (c : Ask) (hc : c.Fits) (R : Fresh Y)
    (l : Fin Y.n) (hl : l.val < 128) (pub : Bytes) (id : nilas.certificate.Identity) (hid : identityOf id = ⟨Y.no, pub, .ofFn R.1⟩) :
    ∃ p', @run X grp id Y.sh ⟨BitVec.ofNat _ (l.val + 1)⟩ (arr 64#usize R.1) (Y.lasting l) (arr 32#usize R.2.1) p c =
      some (p', (step O g p.read (c.call R l pub)).2) ∧ p'.read = (step O g p.read (c.call R l pub)).1 ∧ ProcGood g p' := by
  have D := fun req => dealings O g grp U (arr 64#usize R.1) (Y.lasting l) (arr 32#usize R.2.1) req
  have E := decisions O g grp U
  simp only [show bytes (arr 64#usize R.1).val = List.ofFn R.1 from bytes_arr .., show bytes (arr 32#usize R.2.1).val =
    List.ofFn R.2.1 from bytes_arr ..] at D
  have idle : ∀ c : Ask, run grp id Y.sh ⟨BitVec.ofNat _ (l.val + 1)⟩ (arr 64#usize R.1) (Y.lasting l) (arr 32#usize R.2.1) p c =
      some (p, none) → step O g p.read (c.call R l pub) = (p.read, none) → ∃ p', run grp id Y.sh ⟨BitVec.ofNat _ (l.val + 1)⟩
        (arr 64#usize R.1) (Y.lasting l) (arr 32#usize R.2.1) p c = some (p', (step O g p.read (c.call R l pub)).2) ∧
        p'.read = (step O g p.read (c.call R l pub)).1 ∧ ProcGood g p' := fun c e e' => ⟨p, by rw [e, e'], by rw [e'], hp⟩
  have me : (⟨BitVec.ofNat _ (l.val + 1)⟩ : Usize).val = l.val + 1 := usize_mk_val _ (by have := usize_big; omega)
  cases p with
  | idle => cases c with
    | hello =>
      have h := (D (alloc.vec.Vec.new U8).deref).1 ⟨BitVec.ofNat _ (l.val + 1)⟩
      rw [me] at h
      exact onward_next _ greetedOf _ _ (fun _ => rfl) (fun _ => _root_.id) h
    | _ => exact idle _ rfl rfl
  | greeted x => cases c with
    | join _ τ lives => exact onward_next _ joinedOf _ _ (fun _ => rfl) (fun _ => _root_.id) (hid ▸ (D lives).2.1 x id Y.sh τ fun _ => hp)
    | _ => exact idle _ rfl rfl
  | joined x => cases c with
    | deal req => exact onward_next _ dealtOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((D req).2.2.1 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | dealt x => cases c with
    | check req => exact onward_next _ checkedOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((D req).2.2.2 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | checked x => cases c with
    | echoDeal req => exact onward_next _ echoedOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((E req).1 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | echoed x => cases c with
    | spares req => exact onward_next _ echoedOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((E req).2.1 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | spared x => cases c with
    | echoPlan req => exact onward_next _ plannedOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((E req).2.2.1 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | planned x => cases c with
    | openKey req => exact onward_next _ openedOf _ _ (fun _ => rfl) (fun _ => _root_.id) ((E req).2.2.2.1 x fun _ => hp)
    | _ => exact idle _ rfl rfl
  | opened x => cases c with
    | vouch req =>
      have h := (E req).2.2.2.2 x id (arr 32#usize R.2.1) fun _ => hp
      rw [hid, show bytes (arr 32#usize R.2.1).val = List.ofFn R.2.1 from bytes_arr ..] at h
      refine onward_next _ signerOf _ (fun y => ProcGood g (.signer y)) (fun _ => rfl) (fun _ => _root_.id) (spec_mono h fun r hr => ?_)
      cases r with
      | Err k => exact hr
      | Ok y =>
        refine ⟨hr.1, hr.2, ?_⟩
        obtain ⟨_, e1, e⟩ := bind_ok hr.1
        split_ifs at e
        obtain ⟨_, -, e⟩ := bind_ok e
        obtain ⟨_, -, e⟩ := bind_ok e
        have := congrArg (·.1.session.group) (Except.ok.inj e)
        unfold Session.on at e1
        split at e1
        · exact this.symm.trans ‹_›
        · cases e1
    | _ => exact idle _ rfl rfl
  | signer x =>
    have S := Refine.RangeKeys.signing O g grp U x fun _ => hp.1
    cases c with
    | request req u ctx M => exact signing_stays hp.2 (echo_session ..) (S.1 req ctx M u hc)
    | «open» req => exact signing_stays hp.2 (open_session ..) (S.2.1 req)
    | answer req => exact signing_stays hp.2 (answer_session ..) (S.2.2.1 req)
    | forget v =>
      obtain ⟨y, e, h1, h2⟩ := spec_imp_exists (S.2.2.2.1 v)
      have hy : bytes y.session.group.val = g.mark := (congrArg (·.session.group) h1).trans (by
        unfold Signer.forget; split <;> exact hp.2)
      exact ⟨.signer y, by simp only [run, value_ok e]; rfl, congrArg Local.signer h1, h2 hy, hy⟩
    | _ => exact idle _ rfl rfl
  | gone => cases c <;> exact idle _ rfl rfl

end Refine.RangeKeys.Code
