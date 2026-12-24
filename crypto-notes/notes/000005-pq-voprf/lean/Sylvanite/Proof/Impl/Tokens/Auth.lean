import Sylvanite.Gen.Tokens.Auth
import Sylvanite.Proof.Impl.Tokens.Message
import Sylvanite.Proof.Math.Tokens.AuthRound
/-! auth.rs computes its model. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
namespace Text
open Sylvanite.Tok.Auth

attribute [-simp] bytesV_cons

theorem write_challenge_spec' (c) (h : (challengeV c).WF) :
    message.write_challenge c ⦃ r => bytesV r.val = (challengeV c).enc ⦄ :=
  WP.spec_mono (write_challenge_spec c h) fun _ h => h.1

attribute [local step] kind_spec read_challenge_decode read_token_decode write_challenge_spec'

theorem u8_bv (a b : U8) : a.bv = b.bv ↔ a = b := (U8.eq_equiv_bv_eq a b).symm

theorem bytesV_drop_cons (l : List U8) (i : ℕ) (h : i < l.length) :
    bytesV (l.drop i) = l[i].bv :: bytesV (l.drop (i + 1)) := by rw [List.drop_eq_getElem_cons h]; rfl

@[step] theorem blank_spec (c : U8) : auth.blank c ⦃ r => r = blank c.bv ⦄ := by
  unfold auth.blank blank
  rw [show 32#8 = (32#u8).bv from rfl, show 9#8 = (9#u8).bv from rfl]
  simp only [u8_bv]
  split <;> simp_all

@[step] theorem trim_start_spec (s : Slice U8) :
    auth.trim_start s ⦃ r => bytesV r.val = trimStart (bytesV s.val) ⦄ := by
  have l : auth.trim_start_loop s 0#usize ⦃ i => i.val ≤ s.length ∧ bytesV (s.val.drop i.val) = trimStart (bytesV s.val) ⦄ := by
    unfold auth.trim_start_loop
    apply loop.spec_decr_nat (fun i => s.length - i.val)
      (fun i => i.val ≤ s.length ∧ trimStart (bytesV (s.val.drop i.val)) = trimStart (bytesV s.val))
    · rintro i ⟨h1, h2⟩
      unfold auth.trim_start_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← h2, bytesV_drop_cons _ i.val (by scalar_tac), i3_post, ← i2_post]
        exact (List.dropWhile_cons_of_pos (by simp_all)).symm
      · refine ⟨h1, ?_⟩
        rw [← h2, bytesV_drop_cons _ i.val (by scalar_tac), ← i2_post]
        exact (List.dropWhile_cons_of_neg (by simp_all)).symm
      · refine ⟨h1, ?_⟩
        rw [← h2, show i.val = s.val.length by scalar_tac, List.drop_length]; rfl
    · exact ⟨by simp, rfl⟩
  unfold auth.trim_start
  step with l as ⟨i, h1, h2⟩
  step*

@[step] theorem trim_end_spec (s : Slice U8) :
    auth.trim_end s ⦃ r => bytesV r.val = trimEnd (bytesV s.val) ⦄ := by
  have l : auth.trim_end_loop s s.len ⦃ i => i.val ≤ s.length ∧ bytesV (s.val.take i.val) = trimEnd (bytesV s.val) ⦄ := by
    unfold auth.trim_end_loop
    apply loop.spec_decr_nat (fun i => i.val)
      (fun i => i.val ≤ s.length ∧ trimEnd (bytesV (s.val.take i.val)) = trimEnd (bytesV s.val))
    · rintro n ⟨h1, h2⟩
      unfold auth.trim_end_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← h2, show n.val = i.val + 1 by scalar_tac, bytesV_take_succ _ i.val (by scalar_tac), ← i1_post]
        exact (List.rdropWhile_concat_pos _ _ _ (by simp_all)).symm
      · refine ⟨h1, ?_⟩
        rw [← h2, show n.val = i.val + 1 by scalar_tac, bytesV_take_succ _ i.val (by scalar_tac), ← i1_post]
        exact (trimEnd_concat _ _ (by simp_all)).symm
      · refine ⟨h1, ?_⟩
        rw [← h2, show n.val = 0 by scalar_tac]; rfl
    · exact ⟨by simp, by simp⟩
  unfold auth.trim_end
  dsimp only
  step with l as ⟨i, h1, h2⟩
  step*
  simp_all

@[step] theorem span_spec (s : Slice U8) (a b : U8) :
    auth.span s a b ⦃ r => r.val = span (bytesV s.val) a.bv b.bv ∧ r.val ≤ s.length ⦄ := by
  unfold auth.span auth.span_loop
  apply loop.spec_decr_nat (fun i => s.length - i.val)
    (fun i => i.val ≤ s.length ∧ i.val + span (bytesV (s.val.drop i.val)) a.bv b.bv = span (bytesV s.val) a.bv b.bv)
  · rintro i ⟨h1, h2⟩
    unfold auth.span_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← h2, bytesV_drop_cons _ i.val (by scalar_tac), i3_post, ← i2_post, span, span,
        List.takeWhile_cons_of_pos (by simp_all [u8_bv])]
      simp; omega
    · refine ⟨?_, h1⟩
      rw [← h2, bytesV_drop_cons _ i.val (by scalar_tac), ← i2_post, span, List.takeWhile_cons_of_neg (by simp_all [u8_bv])]
      rfl
    · refine ⟨?_, h1⟩
      rw [← h2, bytesV_drop_cons _ i.val (by scalar_tac), ← i2_post, span, List.takeWhile_cons_of_neg (by simp_all [u8_bv])]
      rfl
    · refine ⟨?_, h1⟩
      rw [← h2, show i.val = s.val.length by scalar_tac, List.drop_length]; rfl
  · exact ⟨by simp, by simp⟩

def strsV (l : List (alloc.vec.Vec U8)) : List Bytes := l.map fun v => bytesV v.val

@[step] theorem elements_spec (s : Slice U8) (h : s.length < Usize.max) :
    auth.elements s ⦃ r => strsV r.val = elements (bytesV s.val) ∧ r.length ≤ s.length + 1 ⦄ := by
  have l : auth.elements_loop s (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) false false 0#usize ⦃ o p =>
      strsV o.val = ((bytesV s.val).foldl Cut.step ⟨[], [], false, false⟩).out ∧
      bytesV p.val = ((bytesV s.val).foldl Cut.step ⟨[], [], false, false⟩).part ∧
      o.length ≤ s.length ⦄ := by
    unfold auth.elements_loop
    apply loop.spec_decr_nat (fun x => s.length - x.2.2.2.2.val)
      (fun x => x.2.2.2.2.val ≤ s.length ∧ ⟨strsV x.1.val, bytesV x.2.1.val, x.2.2.1, x.2.2.2.1⟩ =
        (bytesV (s.val.take x.2.2.2.2.val)).foldl Cut.step ⟨[], [], false, false⟩ ∧
        x.1.length ≤ x.2.2.2.2.val ∧ x.2.1.length ≤ x.2.2.2.2.val)
    · rintro ⟨o, p, q, e, i⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      unfold auth.elements_loop.body
      dsimp only
      split
      · step as ⟨c, hc⟩
        have k1 : c.bv = 44#8 ↔ c = 44#u8 := u8_bv c 44#u8
        have k2 : c.bv = 34#8 ↔ c = 34#u8 := u8_bv c 34#u8
        have k3 : c.bv = 92#8 ↔ c = 92#u8 := u8_bv c 92#u8
        apply WP.spec_bind (Pₘ := fun r => strsV r.1.val = (Cut.step ⟨strsV o.val, bytesV p.val, q, e⟩ c.bv).out ∧
          bytesV r.2.1.val = (Cut.step ⟨strsV o.val, bytesV p.val, q, e⟩ c.bv).part ∧ r.2.2 = q ∧
          r.1.length ≤ i.val + 1 ∧ r.2.1.length ≤ i.val + 1)
        · split
          · split <;> simp only [bind_assoc_eq, bind_tc_ok] <;> step* <;> simp_all [Cut.step, strsV, bytesV]
            scalar_tac
          · step*; simp_all [Cut.step, strsV, bytesV]; scalar_tac
        · rintro ⟨o1, p1, q1⟩ ⟨a1, a2, rfl, a4, a5⟩
          dsimp only at a1 a2 a4 a5 ⊢
          apply WP.spec_bind (Pₘ := fun b : Bool => b = (c = 34#u8 && !e))
          · split <;> simp_all
          rintro b rfl
          apply WP.spec_bind (Pₘ := fun r => r.1 = (Cut.step ⟨strsV o.val, bytesV p.val, q1, e⟩ c.bv).quoted ∧
            r.2 = (Cut.step ⟨strsV o.val, bytesV p.val, q1, e⟩ c.bv).escaped)
          · unfold Cut.step
            simp only [k1, k2, k3]
            clear a1 a2 h2 hc k1 k2 k3
            split_ifs <;> simp_all
          rintro ⟨q2, e2⟩ ⟨b1, b2⟩
          dsimp only at b1 b2 ⊢
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac, by scalar_tac⟩
          rw [hj, bytesV_take_succ _ _ (by scalar_tac), List.foldl_append, ← h2, ← hc, a1, a2, b1, b2]; rfl
      · rw [show i.val = s.val.length by scalar_tac, List.take_length] at h2
        exact (WP.spec_ok _).2 ⟨h2 ▸ rfl, h2 ▸ rfl, by scalar_tac⟩
    · exact ⟨by simp, rfl, by simp, by simp⟩
  unfold auth.elements elements
  step with l as ⟨o, p, h1, h2, h3⟩
  simp only [← h1, ← h2]
  step*
  simp_all [strsV]

def slotV : auth.Slot → Slot
  | .Absent => .absent
  | .One v => .one (bytesV v.val)
  | .Many => .many

def paramsV (p : auth.Params) : Params :=
  ⟨slotV p.challenge, slotV p.token_key, slotV p.max_age, slotV p.extensions, slotV p.token⟩

@[step] theorem no_params_spec : auth.no_params ⦃ r => paramsV r = noParams ⦄ := (WP.spec_ok _).2 rfl

@[step] theorem fill_spec (s) (v : Slice U8) : auth.fill s v ⦃ r => slotV r = (slotV s).fill (bytesV v.val) ⦄ := by
  unfold auth.fill
  cases s <;> step*
  · subst v_post; rfl
  all_goals rfl

@[step] theorem unquote_spec (v : Slice U8) : auth.unquote v ⦃ r => bytesV r.val = unquote (bytesV v.val) ⦄ := by
  unfold auth.unquote unquote
  have k : ∀ c : U8, c.bv = 34#8 ↔ c = 34#u8 := fun c => u8_bv c 34#u8
  simp only [bytesV_len, List.head?_eq_getElem?, List.getLast?_eq_getElem?]
  have g (i : ℕ) (h : i < v.val.length) : (bytesV v.val)[i]? = some 34#8 ↔ v.val[i] = 34#u8 := by
    simp [bytesV, h, ← k]
  step*
  · have e : i3.val = v.val.length - 1 := by scalar_tac
    rw [if_pos ⟨by scalar_tac, (g 0 (by scalar_tac)).2 (by simp_all), e ▸ (g i3.val (by scalar_tac)).2 (by simp_all)⟩,
      r_post, show i6.val = v.val.length - 1 by scalar_tac, List.slice, List.dropLast_eq_take]
    simp [bytesV, List.map_take]

@[step] theorem set_spec (p) (n v : Slice U8) :
    auth.set p n v ⦃ r => paramsV r = (paramsV p).set (bytesV n.val) (bytesV v.val) ⦄ := by
  have a : bytesV [99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8] = ascii "challenge" := by decide
  have b : bytesV [116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8] = ascii "token-key" := by decide
  have c : bytesV [109#u8, 97#u8, 120#u8, 45#u8, 97#u8, 103#u8, 101#u8] = ascii "max-age" := by decide
  have d : bytesV [101#u8, 120#u8, 116#u8, 101#u8, 110#u8, 115#u8, 105#u8, 111#u8, 110#u8, 115#u8] = ascii "extensions" := by decide
  have e : bytesV [116#u8, 111#u8, 107#u8, 101#u8, 110#u8] = ascii "token" := by decide
  unfold auth.set Params.set
  generalize ascii "challenge" = A, ascii "token-key" = B, ascii "max-age" = C, ascii "extensions" = D,
    ascii "token" = E at *
  step* <;> simp_all [paramsV]

@[step] theorem param_spec (p) (e : Slice U8) :
    auth.param p e ⦃ r => paramsV r = (paramsV p).param (bytesV e.val) ⦄ := by
  unfold auth.param Params.param
  rw [show 61#8 = (61#u8).bv from rfl]
  step as ⟨n, h1, h2⟩
  simp only [← h1, bytesV_len]
  clear h1
  step*
  split_ifs <;> first | (exfalso; scalar_tac) | simp_all [bytesV_take, bytesV_drop]

@[step] theorem auth_close_spec (d : alloc.vec.Vec auth.Params) (o) (h : d.length < Usize.max) :
    auth.close d o ⦃ r => r.val.map paramsV = d.val.map paramsV ++ (o.map paramsV).toList ∧
      r.length = d.length + o.toList.length ⦄ := by
  unfold auth.close
  cases o <;> step*
  all_goals simp_all

def itemsV (x : auth.Items) : Items := (x.done.val.map paramsV, x.current.map paramsV)

@[step] theorem element_spec (x : auth.Items) (raw : Slice U8) (h : x.done.length < Usize.max) :
    auth.element x raw ⦃ r => itemsV r = element (itemsV x) (bytesV raw.val) ∧ r.done.length ≤ x.done.length + 1 ⦄ := by
  have a : bytesV [112#u8, 114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8] = ascii "privatetoken" := by decide
  unfold auth.element element
  step as ⟨s, hs⟩
  step as ⟨e, he⟩
  step as ⟨n, hn, hn'⟩
  step as ⟨w, hw, _⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨rest, hr⟩
  have w' : (bytesV e.val).take n.val = bytesV w.val := by simp [hw, bytesV_take]
  rw [hs1, bytesV_drop] at hr
  have k : (bytesV rest.val).head? = some 61#8 ↔ ∃ h : 0 < rest.val.length, rest.val[0] = 61#u8 := by
    rcases rest.val with _ | ⟨c, _⟩ <;> simp [bytesV]
    exact u8_bv c 61#u8
  have z : bytesV e.val = [] ↔ e.val.length = 0 := by simp [bytesV]
  simp only [← hs, ← he, show span (bytesV e.val) 32#8 9#8 = n.val from hn.symm, ← hr, w', z, ne_eq, k]
  clear hs he hn hr w' k z hw hs1
  generalize ascii "privatetoken" = A at *
  rw [show 61#8 = (61#u8).bv from rfl]
  have : x.current.toList.length ≤ 1 := by cases x.current <;> simp
  step*
  all_goals (refine ⟨?_, by scalar_tac⟩; rw [← i1_post])
  all_goals rw [if_neg (show ¬ e.val.length = 0 by scalar_tac)]
  all_goals (simp_all [itemsV])
  all_goals (intro h; simp_all; try scalar_tac)

@[step] theorem items_spec (f : Slice U8) (h : f.length ≤ 2 ^ 20) :
    auth.items f ⦃ r => r.val.map paramsV = items (bytesV f.val) ⦄ := by
  have l (t : alloc.vec.Vec (alloc.vec.Vec U8)) (ht : t.length ≤ 2 ^ 21) :
      auth.items_loop t ⟨alloc.vec.Vec.new _, none⟩ 0#usize ⦃ r =>
        itemsV r = (strsV t.val).foldl element ([], none) ∧ r.done.length ≤ 2 ^ 21 ⦄ := by
    unfold auth.items_loop
    apply loop.spec_decr_nat (fun q => t.length - q.2.val)
      (fun q => q.2.val ≤ t.length ∧ itemsV q.1 = (strsV (t.val.take q.2.val)).foldl element ([], none) ∧
        q.1.done.length ≤ q.2.val)
    · rintro ⟨g, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold auth.items_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
        rw [i2_post, List.take_succ_eq_append_getElem (by scalar_tac), strsV, List.map_append, List.foldl_append,
          ← strsV, ← h2, x1_post, deref_list, v_post]; rfl
      · rw [show i.val = t.val.length by scalar_tac, List.take_length] at h2
        exact ⟨h2, by scalar_tac⟩
    · exact ⟨by simp, rfl, by simp⟩
  unfold auth.items items
  step as ⟨t, h1, h2⟩
  step with l as ⟨x, h3, h4⟩
  rw [← h1, ← h3]
  step*
  exact r_post

theorem residual_eq (α : Type) (e : error.TokenError) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
      (core.convert.FromSame error.TokenError) (.Err e) = .ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem decoded_spec (s) :
    auth.decoded s ⦃ r => (slotV s).decoded = okV (·.map (bytesV ·.val)) r ⦄ := by
  unfold auth.decoded
  cases s <;> step* <;> simp_all [slotV, Slot.decoded, okV]

@[step] theorem required_spec (s) : auth.required s ⦃ r => (slotV s).required = okV (bytesV ·.val) r ⦄ := by
  unfold auth.required Slot.required
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with (_ | _) | _ <;> simp [okV, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem number_spec (s) : auth.number s ⦃ r => (slotV s).number = okV (·.map (·.val)) r ⦄ := by
  unfold auth.number
  cases s <;> step* <;> simp_all [slotV, Slot.number, okV]

@[step] theorem extensions_spec (s t) : auth.extensions s t ⦃ r => (slotV s).ext t = okV (bytesV ·.val) r ⦄ := by
  unfold auth.extensions Slot.ext
  split
  · step as ⟨r, hr⟩
    rw [hr]
    rcases r with (_ | _) | _ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] <;> step* <;>
      simp_all [okV, bytesV_nil]
  · exact (WP.spec_ok _).2 rfl

def _root_.Sylvanite.Impl.Tok.offerV (o : auth.Offer) : Offer :=
  ⟨challengeV o.challenge, o.token_key.map (bytesV ·.val), o.max_age.map (·.val), bytesV o.extensions.val⟩

@[step] theorem offer_spec (p) : auth.offer p ⦃ r => (paramsV p).offer = okV offerV r ⦄ := by
  unfold auth.offer Params.offer
  simp only [paramsV]
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with b | _ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, okV, Option.bind_some]
  swap; · simp [residual_eq]
  step as ⟨r, hr⟩
  rw [deref_list] at hr
  rw [hr]
  rcases r with c | _ <;> simp only [bind_tc_ok, okV, Option.bind_some]
  swap; · simp [residual_eq]
  step as ⟨o, ho⟩
  apply WP.spec_bind (Pₘ := fun t : Bool => (kind (challengeV c).kind).any (·.tagged) = t)
  · rw [show kind (challengeV c).kind = _ from ho]
    cases o <;> exact (WP.spec_ok _).2 rfl
  intro t ht
  rw [ht]
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with k | _ <;> simp only [bind_tc_ok, okV, Option.bind_some]
  swap; · simp [residual_eq]
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with a | _ <;> simp only [bind_tc_ok, okV, Option.bind_some]
  swap; · simp [residual_eq]
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with e | _ <;> simp [residual_eq, okV, offerV]

@[step] theorem _root_.Sylvanite.Impl.Tok.read_offers_spec (f : Slice U8) :
    auth.read_offers f ⦃ r => r.val.map offerV = readOffers (bytesV f.val) ⦄ := by
  have l (t : alloc.vec.Vec auth.Params) : auth.read_offers_loop (alloc.vec.Vec.new _) t 0#usize ⦃ r =>
      r.val.map offerV = (t.val.map paramsV).filterMap Params.offer ⦄ := by
    unfold auth.read_offers_loop
    apply loop.spec_decr_nat (fun q => t.length - q.2.val)
      (fun q => q.2.val ≤ t.length ∧ q.1.val.map offerV = ((t.val.take q.2.val).map paramsV).filterMap Params.offer ∧
        q.1.length ≤ q.2.val)
    · rintro ⟨g, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold auth.read_offers_loop.body
      dsimp only
      split
      · step as ⟨p, hp⟩
        step as ⟨r, hr⟩
        have e : ((t.val.take (i.val + 1)).map paramsV).filterMap Params.offer =
            g.val.map offerV ++ (okV offerV r).toList := by
          rw [List.take_succ_eq_append_getElem (by scalar_tac), List.map_append, List.filterMap_append, ← h2, ← hp, ← hr]
          simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil]
          cases (paramsV p).offer <;> rfl
        cases r <;> simp only [bind_tc_ok] <;> step* <;> refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩ <;>
          rw [i2_post, e] <;> simp_all [okV]
      · rw [show i.val = t.val.length by scalar_tac, List.take_length] at h2
        exact (WP.spec_ok _).2 h2
    · exact ⟨by simp, rfl, by simp⟩
  unfold auth.read_offers readOffers
  simp only [global_simps, bytesV_len]
  split
  · rw [if_neg (by scalar_tac)]; exact (WP.spec_ok _).2 rfl
  · rw [if_pos (by scalar_tac)]
    step as ⟨t, ht⟩
    rw [← ht]; exact l t

def _root_.Sylvanite.Impl.Tok.credV (c : auth.Credential) : Token × Bytes := (tokenV c.token, bytesV c.extensions.val)

@[step] theorem _root_.Sylvanite.Impl.Tok.read_credential_spec (f : Slice U8) :
    auth.read_credential f ⦃ r => okV credV r = readCredential (bytesV f.val) ⦄ := by
  unfold auth.read_credential readCredential readToken
  simp only [global_simps, bytesV_len]
  split
  · rw [if_neg (by scalar_tac)]; exact (WP.spec_ok _).2 rfl
  rw [if_pos (by scalar_tac)]
  step as ⟨t, ht⟩
  rw [← ht]
  split
  · have : t.val.length ≠ 1 := by scalar_tac
    generalize t.val = l at *
    rcases l with _ | ⟨_, _ | _⟩ <;> first | exact (WP.spec_ok _).2 rfl | simp at this
  obtain ⟨p, hp⟩ : ∃ p, t.val = [p] := List.length_eq_one_iff.1 (by scalar_tac)
  step as ⟨p', hp'⟩
  obtain rfl : p' = p := by simpa [hp] using hp'
  simp only [hp, List.map_cons, List.map_nil, paramsV]
  step as ⟨r, hr⟩
  rw [hr]
  rcases r with b | _ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, okV, Option.bind_some]
  swap; · simp [residual_eq]
  step as ⟨r, hr⟩
  rw [deref_list] at hr
  rw [hr]
  rcases r with c | _ <;> simp only [bind_tc_ok, okV, Option.bind_some, Option.map_some]
  swap; · simp [residual_eq]
  step as ⟨o, ho⟩
  rw [show kind (tokenV c).kind = _ from ho]
  rcases o with _ | k
  · exact (WP.spec_ok _).2 rfl
  simp only [Option.map_some, Option.bind_some]
  step as ⟨r, hr⟩
  rw [show (kindV k).tagged = k.tagged from rfl, hr]
  rcases r with e | _ <;> simp [residual_eq, okV, credV]

@[step] theorem put_spec (out : alloc.vec.Vec U8) (a b : Slice U8)
    (h : out.val.length + a.val.length + b.val.length < Usize.max) :
    auth.put out a b ⦃ r => bytesV r.val = bytesV out.val ++ bytesV a.val ++ bytesV b.val ++ ascii "\"" ∧
      r.val.length = out.val.length + a.val.length + b.val.length + 1 ⦄ := by
  unfold auth.put
  step*
  simp_all [bytesV_app]; rfl

@[step] theorem put_extensions_spec (out : alloc.vec.Vec U8) (e : Slice U8)
    (h : out.val.length + 2 * e.val.length + 20 ≤ Usize.max) :
    auth.put_extensions out e ⦃ r => bytesV r.val = bytesV out.val ++ extText (bytesV e.val) ⦄ := by
  have a : bytesV [44#u8, 32#u8, 101#u8, 120#u8, 116#u8, 101#u8, 110#u8, 115#u8, 105#u8, 111#u8, 110#u8, 115#u8, 61#u8, 34#u8] = ascii ", " ++ ascii "extensions" ++ ascii "=\"" := by decide
  unfold auth.put_extensions extText paramText
  rw [← a]
  step*
  · simp_all; omega
  · rw [if_neg fun h => by have := congrArg List.length h; rw [bytesV_len] at this; scalar_tac]
    simp_all
  · rw [if_pos (List.length_eq_zero_iff.1 (by rw [bytesV_len]; scalar_tac))]; simp

@[step] theorem _root_.Sylvanite.Impl.Tok.write_credential_spec (c : auth.Credential) (h : c.extensions.length ≤ 2 ^ 20) :
    auth.write_credential c ⦃ r => bytesV r.val = headerOf (tokenV c.token) (bytesV c.extensions.val) ⦄ := by
  have a : bytesV [80#u8, 114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8, 84#u8, 111#u8, 107#u8, 101#u8, 110#u8, 32#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 61#u8, 34#u8] = ascii "PrivateToken token=\"" := by decide
  have l : (tokenV c.token).enc.length = num(digestBytes + 98) := by simp [tokenV, Token.enc, Token.input, be]
  unfold auth.write_credential headerOf
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  have : v.val.length = num(digestBytes + 98) := by rw [← l, ← hv, bytesV_len]
  rw [← a]
  step* <;> simp_all [alloc.vec.Vec.with_capacity, bytesV_nil] <;> scalar_tac

@[step] theorem _root_.Sylvanite.Impl.Tok.write_offer_spec (o : auth.Offer) (h : (challengeV o.challenge).WF)
    (hk : ∀ k ∈ o.token_key, k.length ≤ 2 ^ 20) (he : o.extensions.length ≤ 2 ^ 20) :
    auth.write_offer o ⦃ r => bytesV r.val = (offerV o).text ⦄ := by
  have a : bytesV [80#u8, 114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8, 84#u8, 111#u8, 107#u8, 101#u8, 110#u8, 32#u8, 99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8, 61#u8, 34#u8] = ascii "PrivateToken challenge=\"" := by decide
  have b : bytesV [44#u8, 32#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 61#u8, 34#u8] = ascii ", " ++ ascii "token-key" ++ ascii "=\"" := by decide
  have c : bytesV [44#u8, 32#u8, 109#u8, 97#u8, 120#u8, 45#u8, 97#u8, 103#u8, 101#u8, 61#u8, 34#u8] = ascii ", " ++ ascii "max-age" ++ ascii "=\"" := by decide
  have l : (challengeV o.challenge).enc.length ≤ 2 ^ 18 := by
    obtain ⟨-, -, h1, h2, -, h3⟩ := h
    simp only [Challenge.enc, vec16, be, List.length_append, List.length_map, List.length_reverse, List.length_range]
    omega
  unfold auth.write_offer Offer.text
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  have : v.val.length ≤ 2 ^ 18 := by rw [← bytesV_len, hv]; exact l
  step as ⟨v1, hv1, hv1'⟩
  · rw [deref_list]; scalar_tac
  rw [deref_list] at hv1 hv1'
  step as ⟨out, ho, ho'⟩
  · simp_all; scalar_tac
  apply WP.spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytesV r.val = bytesV out.val ++
    ((offerV o).tokenKey.elim [] fun k => paramText "token-key" (b64 k)) ∧ r.val.length ≤ 2 ^ 22)
  · simp only [offerV, paramText]
    rcases hh : o.token_key with _ | k
    · simp_all; omega
    · have := hk k hh
      step* <;> simp_all <;> scalar_tac
  rintro o1 ⟨h1, h1'⟩
  apply WP.spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytesV r.val = bytesV o1.val ++
    ((offerV o).maxAge.elim [] fun k => paramText "max-age" (decimal k)) ∧ r.val.length ≤ 2 ^ 23)
  · simp only [offerV, paramText]
    rcases hh : o.max_age with _ | k
    · simp_all; omega
    · have := length_decimal (x := k.val) (by scalar_tac)
      clear h1 ho ho'
      step* <;> simp_all <;> scalar_tac
  rintro o2 ⟨h2, h2'⟩
  step as ⟨r, hr⟩
  · rw [deref_list]; scalar_tac
  rw [hr, h2, h1, ho, hs]
  simp_all [offerV, bytesV_nil]

end Text
end Sylvanite.Impl.Tok
