import Refine.Freshet.Proof.Carry.Deal.Steps
import Refine.Freshet.Proof.Carry.Frame
import Refine.Freshet.Proof.Carry.Joins
/-! # The dealing -/
noncomputable section
namespace Refine.Freshet.Whole.Deal
open Common Rust Spec Prepare Prepare.Sharing Classical Function
open Refine.Nilas (label first bodyBytes padBytes drawnVec used)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length pack_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatMap_range flatten_get flatten_length cut_flatten bind_ok lagrange_eval)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open Aeneas.Std (Slice U8)
open Oracle Frame
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {g : Group} {R : Fresh Y} {x : Joined}
  {sh : Shape} {sid : Bytes} {P : List ℕ} {keys : Keys} {s : State Y} {t : Kept Y} {m m' : Dealing.State Y.G}

theorem own_get {α : Type} [Inhabited α] (hg : g.s = Y.s) (u v : α) (i : Party Y) :
    ((List.replicate g.s.n u).set l v)[i.val]! = if i = l then v else u := by
  rw [hg, Refine.RangeKeys.get_set! _ _ _ _ (by simp), getElem!_pos _ _ (by simp), List.getElem_replicate]
  simp only [Fin.val_inj]
variable (g l R keys) in
/-- The notes of a dealer that sent y. -/
def notedDeal (n : Notes Y) (y : Prepare.Deal) (got : Got Y) : Notes Y := { n with
  links := fun j => some ⟨n.sid, y.front, y.parcels[j.val]!, keys.secrets[j.val]!, R.grain j, R.leaf j⟩
  got := update n.got l (some got), hashed := frontStrings g n.sid (l + 1) y.front ++ n.hashed, seed := some R.seed }
theorem Ready.after {req : Slice U8} (h : Ready Y a l g R x (bytes req.val) sh sid P keys) (n : Notes Y) (got z) (y : Prepare.Deal) :
    n.after g l R got (.joined x) (.deal req) (.dealt z) (y.front :: y.back :: y.parcels) = notedDeal l g R keys n y got := by
  simp only [Notes.after, notedDeal, h.secret, List.getElem!_cons_zero, List.getElem!_cons_succ]
/-- What the dealer holds after its dealing. -/
theorem Ready.held {req once σ} (h : Ready Y a l g R x req sh sid P keys) (hl : l ∉ Y.C) (ho : oneTime Y.O x.once = .ok once)
    (hσ : sealOf g l (turn g T κ l R) sh sid keys (outOf T a.2 κ l) once = some σ) {N : Party Y → Notes Y} {n : Notes Y} {p : Dealing.Process Y.G}
    (hs : n.sid = sid) (none : ∀ i, n.got i = none ∧ p.got i = none)
    (hN : N l = notedDeal l g R keys n (sends T a κ l g R sh sid keys once σ) (DealOut.got (outOf T a.2 κ l))) :
    HeldRel T a g κ l N (Take.gets p l (DealOut.got (outOf T a.2 κ l)) (heldOf T κ l l)) (zeroDealt T a κ l g R x sh sid P keys).held
      (trueDealt T a κ l g R x sh sid P keys).held := by
  obtain ⟨f1, f2, f3, f4, -⟩ := h.passes ho hσ
  have hn : g.s.n = Y.s.n := by rw [h.hg]
  have rep {α : Type} [Inhabited α] (u : α) (i : Party Y) : (List.replicate g.s.n u)[i.val]! = u := by
    rw [getElem!_pos _ _ (by simp [hn]), List.getElem_replicate]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, by simp only [zeroDealt, trueDealt, dealtWith, List.length_set, List.length_replicate, hn, and_self], ⟨rfl, rfl⟩,
    fun i hi => ?_, fun i y hy => ?_, ⟨rfl, fun j => ⟨_, by rw [hN]; rfl, by rw [hN]; rfl, by rw [hs]; exact ofFn_get _ j⟩⟩, fun i => ?_, fun i => ?_⟩
  · have ne : i ≠ l := fun c => by rw [hN, c, notedDeal] at hi; simp only [update_self] at hi; cases hi
    simp only [zeroDealt, trueDealt, dealtWith, own_get h.hg, if_neg ne, rep, Take.gets, update_of_ne ne, (none i).2, and_self]
  · rw [hN] at hy
    obtain rfl : l = i := by
      by_contra c
      rw [notedDeal] at hy
      simp only [update_of_ne (Ne.symm c), (none i).1] at hy
      cases hy
    obtain rfl : DealOut.got (outOf T a.2 κ l) = y := Option.some.inj ((update_self l _ n.got).symm.trans hy)
    simp only [zeroDealt, trueDealt, dealtWith, own_get h.hg, if_true, if_neg hl, hN, notedDeal, hs]
    exact ⟨_, _, update_self .., rfl, rfl, rfl, fun c => absurd rfl c, ⟨_, List.subset_append_left .., by rw [f1], by rw [f2, f3], f4, fun c => absurd c hl⟩,
      rfl, rfl, trivial, trivial, trivial, _, rfl, rfl, rfl, fun c => absurd rfl c⟩
  · simp only [trueDealt, dealtWith, rep, Bool.false_eq_true, if_false]
  · simp only [trueDealt, dealtWith, rep, Bool.false_eq_true, false_imp_iff]

variable (κ l m m') in
/-- The model's state grows by the dealing of l and what l takes. -/
def Grown : Prop := ModelAt κ l m m' ∧ (∃ got, m'.proc κ l = { m.proc κ l with got := got }) ∧ ∀ j, (m'.proc κ j).inbox l = (m.proc κ j).inbox l
theorem grown_dealt (hd : ¬ m.dealt κ l) : Grown κ l m (dealtModel T a κ l m) := by
  refine ⟨(ModelAt.act (T := T) (a := a) .deal _ (by rw [act_deal T a hd]; exact (PMF.mem_support_pure_iff ..).2 rfl)).trans
    (.put (q := Take.gets ..) rfl (fun _ => id) (fun _ => id) fun _ _ => id), ⟨_, put_at _⟩, fun j => ?_⟩
  by_cases c : j = l
  · rw [c, dealtModel, put_at]; rfl
  · rw [dealtModel, put_away _ fun e => c (Prod.mk.inj e).2]
/-- A refusal ends the process. -/
theorem rel_gone {grp p' err} {req : Slice U8} (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hx : (s.hall.proc κ l).read = .joined x)
    (hz : t.hall.proc κ l = .joined x) (early : Before (m.proc κ l) false false) (gr : Grown κ l m m') (e : p'.read = .gone) {R' : Fresh Y} :
    let g := groupOf Y a grp; let y := closed g T a s κ l (.deal req) R (s.hall.proc κ l) p' (some (.error err))
    p'.Good g → y.2.sound → none = y.1 ∧
      Rel T a k y.2 (relayed g κ l R' t (t.hall.proc κ l) (.deal req) (plainly (.gone, some (.error err)) t)) m' := by
  intro g y good sound
  obtain ⟨model, ⟨got, hm⟩, box⟩ := gr
  have plain : y = (none, moved g T a s κ l (.deal req) R (s.hall.proc κ l) p' (some (.error err))) := by
    unfold y closed; rw [hx, e]
  have kept : KeptAt κ l t (plainly (.gone, some (.error err)) t : Served Y).2.2.2.2 := .refl h.running
  have S := stays_after (p' := p') (r := some (.error err)) (R := R) (R' := R') h hg hl (c := .deal req) trivial kept model
  have hn : (relayed g κ l R' t (t.hall.proc κ l) (.deal req) (plainly (.gone, some (.error err)) t)).notes κ l = t.notes κ l := by
    rw [relayed_notes, hz]; rfl
  have same : y.2.streams = s.streams ∧ y.2.pads = s.pads ∧ y.2.vouched = s.vouched := by rw [plain]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [plain], rel_dealt (c := .deal req) h hg hl trivial good sound kept model (by rw [hn, noted, hx, e, h.notes]; rfl) (by rw [e]; trivial)
    ⟨S.named (by rw [hn]) (by rw [hn]), S.links (by rw [hn]) (by rw [hn]) rfl, S.out rfl, S.passes (by rw [hn]) (by rw [same.1]),
      S.echoed (by rw [hn]) (by rewrite [hn]; exact fun _ c => c) (by rw [hn]) (by rw [hn]),
      S.decided (by rw [hn]) (.inl (by rw [hn])) (by rewrite [hn]; exact fun _ c => c) (by rw [hn]; exact fun _ c _ => c) (by rw [hn]) (by rw [hn]) (by rw [hm]) (by rw [hm]),
      S.columns (by rw [hn]) (by rw [same.2.1]) rfl rfl (.inr (early.1 rfl)) box, S.finals (by rw [hm]) (.inl (by rw [hm])),
      S.unvoted (by rw [hm]) (by rw [hm]) (by rw [hm]) rfl⟩ nofun (S.vouched same.2.2 rfl rfl (by rw [hm]))
    (closed_fair h.truly fun _ _ _ _ _ c => by rw [e] at c; cases c)⟩

theorem follows (req) : Follows T a k (.ask κ l (.deal req)) := by
  refine follows_offered trivial fun s t m grp h hg hl _ => ?_
  intro g p z o
  refine ⟨turn g T κ l, law_turn .., fun R p' r good e sound v hv => ?_⟩
  have L := lifts h hg κ hl
  have F := facts h hg κ
  obtain ⟨xr, hp⟩ : ∃ xr, p = .joined xr := by
    revert o; cases p <;> first | exact fun _ => ⟨_, rfl⟩ | exact False.elim
  have sd : (joinedOf xr).seeds.length = Y.s.n := by
    have := Frame.good h hg κ l
    rw [show s.hall.proc κ l = _ from hp] at this
    exact this.2.2.2.2.1
  have hx : (s.hall.proc κ l).read = .joined (joinedOf xr) := by rw [show s.hall.proc κ l = _ from hp]; rfl
  generalize joinedOf xr = x at sd hx
  rw [hx] at L
  obtain ⟨z, hz⟩ : ∃ z, t.hall.proc κ l = .joined z := by
    revert L; cases t.hall.proc κ l <;> first | exact fun _ => ⟨_, rfl⟩ | exact False.elim
  rw [hz] at L
  obtain ⟨rfl, ses, seeds, nd, none, early⟩ := L
  have full : (t.notes κ l).seeds ≠ [] := fun c => by rw [seeds] at c; rw [c] at sd; exact l.pos.ne sd
  have sid := (F.named l full).2
  cases hf : forgedJoin g t z (bytes req.val) with
  | some f =>
    rw [show serves g κ l (turn g T κ l R) t (t.hall.proc κ l) (.deal req) = pure (plainly (.gone, .none) { t with forged := some f }) by
      rw [hz, serves, hf]; rfl, below_pure, PMF.mem_support_pure_iff] at hv
    exact .inl (hv ▸ .inl rfl)
  | none =>
  refine .inr ?_
  have eO : oraclesFor g T a s κ l R (.joined z) (.deal req) = dealer T a κ l g R z (bytes req.val) := by
    rw [dealer, ses, ← h.notes]; rfl
  have run : serves g κ l (turn g T κ l R) t (t.hall.proc κ l) (.deal req) = deals g κ l (turn g T κ l R) t z (bytes req.val) := by
    rw [hz, serves, hf]; rfl
  rw [show p.read = _ from hx, eO, under, step] at e
  rw [run] at hv
  have gone : ∀ err m', z.deal (dealer T a κ l g R z (bytes req.val)) g (bytes req.val) (.ofFn R.seed) (bytes (Y.lasting l).val) = .error err →
      below T a k (deals g κ l (turn g T κ l R) t z (bytes req.val)) m = PMF.pure (plainly (.gone, some (.error err)) t, m') → Grown κ l m m' →
      v.1.2.1 = r ∧ v.1.2.2.1 = (closed g T a s κ l (.deal req) R p p' r).1 ∧ Rel T a k (closed g T a s κ l (.deal req) R p p' r).2
        (relayed g κ l (turn g T κ l R) t (t.hall.proc κ l) (.deal req) v.1) v.2 := fun err m' e1 e2 gr => by
    rw [e1] at e
    rw [e2, PMF.mem_support_pure_iff] at hv
    obtain ⟨e3, rfl⟩ := Prod.mk.inj e
    subst hv
    exact ⟨rfl, rel_gone h hg hl hx hz early gr e3 good sound⟩
  have still : Grown κ l m m := ⟨.refl, ⟨_, rfl⟩, fun _ => rfl⟩
  cases hK : z.admit Y.O g (bytes req.val) >>= fun P => sealAll Y.O g P ((bytes req.val).drop g.s.n) (.ofFn R.coins) with
  | error err =>
    obtain ⟨e1, e2⟩ := refused (T := T) (a := a) (κ := κ) (l := l) (t := t) rfl hK (bytes (Y.lasting l).val)
    exact gone err m e1 (by rw [e2]; rfl) still
  | ok keys =>
  obtain ⟨P, hP, hK⟩ := bind_ok hK
  have rd : Ready Y a l g R z (bytes req.val) (shapeOf (Y.sh κ)) (t.notes κ l).sid P keys :=
    ⟨h.ok, rfl, rfl, sizes h.ok rfl κ, shape_fits h.ok rfl κ, ses, sid, hP, hK⟩
  have dl := rd.deal (T := T) (κ := κ) (bytes (Y.lasting l).val)
  cases ho : oneTime Y.O z.once with
  | error err => exact gone err m (by rw [dl, ho]; rfl) (by rw [rd.deals_refused ho]; rfl) still
  | ok once =>
  have rn := rd.deals_run (T := T) (k := k) (t := t) hl nd (none l).2 ho
  have gr := grown_dealt (T := T) (a := a) nd
  simp only [ho, bind, Except.bind] at dl
  cases hσ : sealOf g l (turn g T κ l R) (shapeOf (Y.sh κ)) (t.notes κ l).sid keys (outOf T a.2 κ l) once with
  | none => exact gone _ _ (by rw [dl, hσ]; rfl) (by rw [rn, hσ]; rfl) gr
  | some σ =>
  obtain ⟨y, hy⟩ : ∃ y, sends T a κ l g R (shapeOf (Y.sh κ)) (t.notes κ l).sid keys once σ = y := ⟨_, rfl⟩
  rw [hσ, Option.elim_some, hy] at dl rn
  rw [dl] at e
  rw [rn, PMF.mem_support_pure_iff] at hv
  obtain ⟨e, hr⟩ := Prod.mk.inj e
  replace hr : (some (.ok (y.front :: y.back :: y.parcels, .none)) : Told) = r := hr.symm
  obtain ⟨v, m'⟩ := v
  obtain ⟨hu, rfl⟩ := Prod.mk.inj hv
  replace hv := hu.symm
  obtain ⟨model, -, box⟩ := gr
  have hm : (dealtModel T a κ l m).proc κ l = _ := put_at _
  have cl : (closed g T a s κ l (.deal req) R p p' r).1 = some (outOf T a.2 κ l,
      fun j => if j ∈ Y.C then (secretsOf g z (bytes req.val) R j, streamsOf g T κ l R j) else ([], [])) ∧ let s' := (closed g T a s κ l (.deal req) R p p' r).2
      s'.streams κ l = streamsOf g T κ l R ∧ s'.pads = s.pads ∧ s'.vouched = s.vouched := by
    unfold closed; rw [show p.read = _ from hx, e]; exact ⟨rfl, update_at .., rfl, rfl⟩
  refine ⟨by rw [← hv, ← hr], by rw [← hv, cl.1], ?_⟩
  have kept : KeptAt κ l t v.2.2.2.2 := hv ▸ ⟨rfl, h.running, fun _ c => c, fun _ => by simp only [update_self, Option.isSome_some],
    fun _ _ c => ⟨update_away _ _ c, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have S := stays_after (p' := p') (r := r) (R := R) (R' := turn g T κ l R) h hg hl (c := .deal req) trivial kept model
  generalize ht : relayed g κ l (turn g T κ l R) t (t.hall.proc κ l) (.deal req) v = t' at S
  let z' := zeroDealt T a κ l g R z (shapeOf (Y.sh κ)) (t.notes κ l).sid P keys
  have hn : t'.notes κ l = notedDeal l g R keys (t.notes κ l) y (DealOut.got (outOf T a.2 κ l)) := by
    rw [← ht, relayed_notes, hz, ← hv]; exact rd.after _ _ z' y
  have out : t'.out κ l = some (outOf T a.2 κ l) := by rw [← ht, ← hv]; exact update_at ..
  have same : t'.pads = t.pads ∧ t'.parts = t.parts ∧ t'.sent = t.sent ∧ t'.vouched = t.vouched ∧ t'.keys = t.keys := by
    rw [← ht, ← hv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have more : (t.notes κ l).hashed ⊆ (t'.notes κ l).hashed := by rw [hn]; exact List.subset_append_right ..
  subst ht
  refine rel_dealt (c := .deal req) h hg hl trivial good sound kept model ?_ ?_
    ⟨S.named (by rw [hn]; rfl) (by rw [hn]; rfl), fun j u hu => ?_, fun u hu => ⟨hl, Option.some.inj (hu.symm.trans out)⟩, fun j hj ne u hu seed => ?_,
      S.echoed (by rw [hn]; rfl) more (by rw [hn]; rfl) (by rw [hn]; rfl),
      S.decided (by rw [hn]; rfl) (.inr ⟨early.1 rfl, early.2.1 rfl⟩) more (fun u hu c => ?_) (by rw [hn]; rfl) (by rw [hn]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl),
      S.columns (by rw [hn]; rfl) (by rw [cl.2.2.1]) (by rw [same.1]) (by rw [same.2.1]) (.inr (early.1 rfl)) box,
      S.finals (by rw [hm]; rfl) (.inl (by rw [hm]; rfl)), S.unvoted (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [same.2.2.1])⟩
    (by rw [← hv]; nofun) (S.vouched cl.2.2.2 same.2.2.2.1 (by rw [same.2.2.2.2]) (by rw [hm]; rfl))
    (closed_fair h.truly fun _ _ _ c1 c2 _ => by
      cases hx.symm.trans c1; cases c2; exact Joins.trueKeys h hg ses full hf (closed_unmet hx e sound))
  · rw [hn, noted, hx, e, ← hr, h.notes]; exact (rd.after ..).symm
  · rw [e, show v.1 = _ by rw [← hv]]
    refine ⟨rfl, by rw [SessionRel, hn]; exact ses, by rw [hn]; exact seeds, by rw [hm]; exact rd.held hl ho hσ rfl none (hy ▸ hn), fun i => ?_,
      by rw [hm]; exact early, by rw [hn, notedDeal]; simp only [update_self, Option.isSome_some]⟩
    rw [hn, notedDeal]
    simp only [trueDealt, dealtWith, own_get rd.hg]
    by_cases c : i = l
    · simp only [c, if_true, update_self, Option.isSome_some]
    · simp only [if_neg c, update_of_ne c, (none i).1]; exact ⟨nofun, nofun⟩
  · rw [hn] at hu ⊢
    cases hu
    exact ⟨hl, by simp only [dealtModel, Dealing.State.put, update_self], out, rfl, sid⟩
  · rw [hn] at hu
    cases hu
    obtain ⟨-, f2, -, -, f5⟩ := rd.passes ho hσ
    rw [hy] at f2 f5
    rw [cl.2.1]
    exact fun c dec => ⟨f5 j hj seed c dec, f2⟩
  · rw [hn] at hu
    refine (List.mem_append.1 hu).resolve_left fun b => ?_
    simp only [frontStrings, List.mem_cons, List.not_mem_nil, or_false] at b
    rcases b with rfl | rfl <;> revert c <;> dsimp only <;> decide

end Refine.Freshet.Whole.Deal

namespace Refine.Freshet.Whole
variable [Lock] {Y : Setting} {T : Y.Table} {a : Common.Rho × Common.Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
theorem follows_deal (req) : Follows T a k (.ask κ l (.deal req)) := Deal.follows req

end Refine.Freshet.Whole
