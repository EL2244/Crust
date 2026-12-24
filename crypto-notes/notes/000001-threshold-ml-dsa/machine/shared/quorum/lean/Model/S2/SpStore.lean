import Model.S2.SpStoreA
namespace E2E.S2.Sp.St
open MM Fields Classical Skel Skel.Dist E2E.RO
open E2E.TR (GK SB isVal kst)
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {A B : GK K → Option Big} {s : ISt K} {p : Table (GK K) Big} {cd : Codec}

def RR (A B : GK K → Option Big) (a b : BA K × ISt K) : Prop := a.1 = b.1 ∧ ∃ p, a.2 = wp b.2 p ∧ Ag A B p b.2.priv
theorem out (H : Ag A B p s.priv) (a : BA K) : PB (K := K) (RR A B) (.ret (a, wp s p)) (.ret (a, s)) := .ret ⟨rfl, p, rfl, H⟩
theorem give_pb (H : Ag A B p s.priv) (n) : PB (RR A B) ((wp s p).give n) (s.give n) := out (s := s.push n) H _
theorem again_pb (H : Ag A B p s.priv) (c) : PB (RR A B) ((wp s p).again c) (s.again c) := out (s := s.push c.2) H _

noncomputable def rkey (s : ISt K) : BQ K → Option (GK K)
  | .ro c => own s c
  | .derive h c => ownV s (s.name h) c
  | .eval h c => if isVal (s.name h) then ownV s (s.name h) c else some (s.name h, c)
  | .check h c _ _ => ownV s (s.name h) c
  | _ => none
theorem wkey_eq (s : ISt K) (q : BQ K) : wkey s q = (rkey s q).filter fun k => isW k.2 := by cases q <;> rfl
theorem wkey_iff {q : BQ K} {k : GK K} : wkey s q = some k ↔ rkey s q = some k ∧ isW k.2 := by
  rw [wkey_eq, Option.filter_eq_some_iff, decide_eq_true_iff]

theorem derive_val {h c v} (e : s.name h = .val v) :
    boxG cd true s (.derive h c) = s.callG (.key v c) fun s x => s.give (.val (x.take c.len)) := by simp only [boxG, e]
theorem eval_val {h c v} (e : s.name h = .val v) :
    boxG cd true s (.eval h c) = s.callG (.key v c) fun s x => .ret (.big x, s) := by simp only [boxG, e]
theorem check_val {h c n tag v} (e : s.name h = .val v) :
    boxG cd true s (.check h c n tag) = s.callG (.key v c) fun s x => .ret (.bit (decide (tag = x.take n)), s) := by simp only [boxG, e]
theorem eval_W {h c} (e : isVal (s.name h) = false) (w : isW c) :
    boxG cd true s (.eval h c) = s.under (s.name h) c fun s x => .ret (.big x, s) := by
  cases c <;> first | exact w.elim | (simp only [boxG]; cases z : s.name h <;> first | rfl | (rw [z] at e; cases e))
theorem val_or (n : KN K) : (∃ v, n = .val v) ∨ isVal n = false := by cases n <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩
theorem ownV_val {n : KN K} {c k} (h : ownV s n c = some k) : ∃ v, n = .val v ∧ own s (.key v c) = some k := by
  cases n <;> first | exact ⟨_, rfl, h⟩ | cases h

theorem boxG_pb (H : Ag A B p s.priv) (q : BQ K) (hq : OkQ q) (hk : ∀ k, rkey s q = some k → Fine A B k) :
    PB (RR A B) (boxG cd true (wp s p) q) (boxG cd true s q) := by
  cases q with
  | hash x => exact .coin fun r => out (s := { s with τ := r.2 }) H _
  | ro c =>
    simp only [boxG, w_own]
    exact .ite (fun _ => out H _) fun _ => callG_pb H c hk fun _ _ _ H => out H _
  | ek q => exact .ask fun a => by cases a <;> first | exact out H _ | exact .fail
  | mention y => exact out (s := { s with seen := y :: s.seen }) H _
  | tell h => simp only [boxG, w_name]; exact out H _
  | hedge q => exact give_pb H _
  | sum sk b => simp only [boxG, w_name, w_bytes]; exact out H _
  | derive h c =>
    rcases val_or (s.name h) with ⟨v, e⟩ | e
    · rw [derive_val e, derive_val (s := wp s p) e]
      exact callG_pb H _ (fun x z => hk x (by simp only [rkey, e]; exact z)) fun _ _ _ H => give_pb H _
    · simp only [boxG, w_name, w_priv]
      split
      · next z => rw [z] at e; cases e
      · exact give_pb H _
      · rw [H.1 (_, .vtag ..) id]; generalize look s.priv _ = o; cases o <;> exact give_pb H _
      · exact give_pb H _
  | enc sv tk i j q =>
    simp only [boxG, w_name, w_encs]
    split
    · exact again_pb H _
    · refine .ask fun a => ?_
      cases a with
      | ct ct k => exact .ite (fun _ => .fail) fun _ => again_pb (s := { s with encs := _ :: s.encs, made := _ :: s.made }) H _
      | _ => exact .fail
  | encTo sv tk i j e =>
    simp only [boxG, w_name, w_encs]
    split
    · exact again_pb H _
    · exact .coin fun r => again_pb (s := { s with encs := _ :: s.encs }) H _
  | dec q ct =>
    refine .ask fun a => ?_
    simp only [w_made]
    split <;> first | exact give_pb (s := { s with decd := ct :: s.decd }) H _ | exact .fail
  | pair a b i j cx lo hi =>
    simp only [boxG]
    rw [w_name]
    refine half_pb H _ id fun s p u H => ?_
    try dsimp only
    rw [w_name]
    refine half_pb H _ id fun s p v H => ?_
    try dsimp only
    split <;> exact give_pb H _
  | eval h c =>
    rcases val_or (s.name h) with ⟨v, e⟩ | e
    · rw [eval_val e, eval_val (s := wp s p) e]
      exact callG_pb H _ (fun x z => hk x (by simp only [rkey, e]; exact z)) fun _ _ _ H => out H _
    · have f : Fine A B (s.name h, c) := hk _ (by simp only [rkey, e]; rfl)
      simp only [boxG, w_name, w_priv]
      split
      · next z => rw [z] at e; cases e
      · exact send_pb cd H _ id fun _ _ _ H => out H _
      · rw [H.1 (_, .nonce ..) id]
        generalize look s.priv _ = o
        cases o with
        | some x => exact out H _
        | none =>
          exact .coin fun x => .ite (fun _ => .fail) fun _ =>
            out (s := { s with priv := (_, x) :: s.priv, seen := x.y :: s.seen }) (H.cons (k := (_, .nonce ..)) id x) _
      · exact under_pb H f fun _ _ _ H => out H _
  | check h c n tag =>
    rcases val_or (s.name h) with ⟨v, e⟩ | e
    · rw [check_val e, check_val (s := wp s p) e]
      exact callG_pb H _ (fun x z => hk x (by simp only [rkey, e]; exact z)) fun _ _ _ H => out H _
    · simp only [boxG, w_name, w_priv]
      split
      · next z => rw [z] at e; cases e
      · rw [H.1 (_, c) hq]; exact out H _
  | vkey th i w l =>
    refine comps_pb th i w _ H fun s p r H => ?_
    simp only [w_bytes, w_tagOf H, w_known H, w_waiting]
    refine .ite (fun _ => give_pb (s := { s with opened := _ :: s.opened }) H _) fun _ => .ite (fun _ => give_pb H _) fun _ =>
      sendAll_pb cd _ (tags_plain _) H fun s p H => ?_
    rw [w_tagOf H]; exact give_pb (s := { s with opened := _ :: s.opened }) H _
  | «seal» sk th i w m hs =>
    simp only [boxG]
    rw [w_name, w_bytes, w_oldest, w_pend]
    split
    · refine exposeAll_pb _ H fun s p H => callG_pb H _ (fine_key id) fun s p z H => ?_
      try dsimp only
      rw [w_vals]; exact out H _
    · exact out H _
    · exact .coin fun z => out (s := { s with pend := _ :: s.pend }) H _
    · refine .ite (fun _ => tieAll_pb _ H fun s p _ H => out (s := { s with pend := _ :: s.pend }) H _) fun _ =>
        exposeAll_pb _ H fun s p H => ?_
      rw [w_vals]; exact out (s := { s with pend := _ :: s.pend }) H _

theorem callG_own {α : Type} {c k} (e : own s c = some k) (f : ISt K → Big → KP K α) : s.callG c f = s.under k.1 k.2 f := by
  unfold ISt.callG; rw [e]
theorem boxG_under {q : BQ K} {k : GK K} (h : wkey s q = some k) : ∃ f, ∀ p, boxG cd true (wp s p) q = (wp s p).under k.1 k.2 f := by
  obtain ⟨r, w⟩ := wkey_iff.1 h
  cases q with
  | ro c =>
    refine ⟨fun s b => .ret (.big b, s), fun p => ?_⟩
    have e : own (wp s p) c = some k := by rw [w_own]; exact r
    simp only [boxG]
    have ne : ¬ (¬ isApart c ∧ own (wp s p) c = none) := fun z => by have y := z.2; rw [e] at y; cases y
    rw [if_neg ne, callG_own e]
  | derive a c =>
    obtain ⟨v, e, o⟩ := ownV_val r
    exact ⟨_, fun p => (derive_val (s := wp s p) e).trans (callG_own (by rw [w_own]; exact o) _)⟩
  | check a c n tag =>
    obtain ⟨v, e, o⟩ := ownV_val r
    exact ⟨_, fun p => (check_val (s := wp s p) e).trans (callG_own (by rw [w_own]; exact o) _)⟩
  | eval a c =>
    rcases val_or (s.name a) with ⟨v, e⟩ | e
    · have o : own s (.key v c) = some k := by simp only [rkey, e] at r; exact r
      exact ⟨_, fun p => (eval_val (s := wp s p) e).trans (callG_own (by rw [w_own]; exact o) _)⟩
    · have o : (s.name a, c) = k := by simp only [rkey, e] at r; exact Option.some.inj r
      subst o
      exact ⟨_, fun p => eval_W (s := wp s p) e w⟩
  | _ => cases r
theorem kst_E (nk cm : Nat) (x : SB K) (q : BQ K) (F : BA K × SB K → Rat) : (kst K cd nk cm x q).E F =
    ((boxG cd true x.1 q).run (kemSys K.toKem nk cm false).step x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := E_map _ _ _
theorem kst_supp (nk cm : Nat) (x : SB K) (q : BQ K) {r} (h : ((boxG cd true x.1 q).run (kemSys K.toKem nk cm false).step x.2).Supp r) :
    (kst K cd nk cm x q).Supp (r.1.1, (r.1.2, r.2)) := supp_bind' h (supp_pure' _)
end E2E.S2.Sp.St

namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist E2E.RO E2E.S2.Sp.St
theorem store (K : Kem1) : StmtStore K := by
  intro _ cd nk cm q
  refine ⟨fun x k h hn F => ?_, fun A B x y W hq hk F F' hF => ?_⟩
  · obtain ⟨f, e⟩ := boxG_under (cd := cd) h
    have e0 : boxG cd true x.1 q = x.1.under k.1 k.2 f := e x.1.priv
    rw [kst_E, e0]
    simp only [ISt.under, Prog.run, E_bind]
    rw [E_lazy_none hn, ← SB.unifT_eq]
    refine E_congr _ fun b => ?_
    have e1 : boxG cd true (addP x k b).1 q = (addP x k b).1.under k.1 k.2 f := e _
    rw [kst_E, e1]
    simp only [ISt.under, Prog.run, E_bind]
    have e2 : look (addP x k b).1.priv (k.1, k.2) = some b := (SB.look_cons ..).trans (if_pos rfl)
    exact Eq.symm (Eq.trans (E_lazy_some e2 _) rfl)
  · obtain ⟨s, k⟩ := y
    obtain ⟨⟨p, e⟩, H⟩ : (∃ p, x = (wp s p, k)) ∧ Ag A B x.1.priv s.priv := ⟨⟨_, W.1⟩, W.2⟩
    subst e
    rw [kst_E, kst_E]
    refine boxG_pb (cd := cd) H q hq (fun z r => ?_) _ k _ _ fun a b sa sb ⟨⟨e1, p', e2, H'⟩, e3⟩ =>
      hF _ _ (kst_supp nk cm (wp s p, k) q sa) (kst_supp nk cm (s, k) q sb) e1 ⟨?_, ?_⟩
    · by_cases w : isW z.2
      · exact .inr (hk z (wkey_iff.2 ⟨r, w⟩))
      · exact .inl w
    · show (a.1.2, a.2) = _
      rw [e2, e3]; rfl
    · show Ag A B a.1.2.priv b.1.2.priv
      rw [e2]; exact H'

end E2E.S2.Sp
