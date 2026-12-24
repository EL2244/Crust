import Refine.MoulinMajorityFull.Proof.CoordinatorCodedBase
import Refine.MoulinMajorityFull.Proof.CoordinatorCodedPlan
import Refine.MoulinMajorityFull.Proof.CoordinatorRef
open Refine.MoulinMajorityFull.Plan MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cd
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std.WP moulin_majority_full
open Aeneas.Std (Result U8)
open Refine.MoulinMajorityFull.Plan (Sound)
variable {G : Setup} {X : MoulinMajority.Rust.Ext} {k : Kit G} {j₀ i : Party G} {key : KeyInfo} {ρ : Rels} {t : MoulinMajority.Task G}

section
variable (ok : G.Ok) (h : CodeRef ρ X k j₀ key)
include ok h
theorem both_closing {r u} (e : BatchIs ρ t r u) (v c) : Both X.toTables (closing ofModel t i (model k.K key) u v c)
    (closing ofResult t i (code j₀) r v c) fun a b => a.1 = b.1 ∧ BatchIs ρ t b.2 a.2 := by
  unfold closing
  refine (both_words ok _ _ _).bind ?_
  rintro ⟨w, _⟩ _ ⟨rfl, sh⟩
  refine (both_feed (h.complaint t) _ sh r u e).bind ?_
  rintro ⟨y, u'⟩ ⟨_, r'⟩ ⟨rfl, e'⟩
  dsimp only
  split_ifs
  exacts [both_broke, both_pure ⟨rfl, e'⟩, both_pure ⟨rfl, e'⟩]
theorem both_phases (c) : ∀ n {r u}, BatchIs ρ t r u → ∀ signed,
    Both X.toTables (signingSessions ofModel t i (model k.K key) c n u signed) (signingSessions ofResult t i (code j₀) c n r signed) Eq
  | 0, _, _, _, _ => both_pure rfl
  | n + 1, r, u, e, signed => by
    erw [signingSessions, signingSessions]
    refine both_same fun a => ?_
    rcases a.request with _ | ⟨ts, msg⟩
    · exact both_pure rfl
    refine Both.call (h.attempts t r u e) fun l left left' rn q => ?_
    obtain rfl : left = left' := q.symm
    obtain rfl : left = u.attempts := Option.some.inj (rn.unique (runs_pure _)).2
    dsimp only
    split_ifs with c₁
    swap; · exact both_throw _
    have few : ts.length ≤ 32 := c₁.2.1.length_le.trans (by
      unfold Session.attempts; cases u.ready; exacts [by simp, (List.length_filter_le _ _).trans (by simp)])
    refine Both.call (h.opens t r u _ msg e few c₁.2.2) ?_
    rintro _ ⟨o, u₁⟩ ⟨o', r₁⟩ - ⟨q, e₁⟩
    cases q with
    | none => exact both_broke
    | @some a b q =>
      obtain ⟨s, op⟩ := a; obtain ⟨w, _⟩ := b; obtain ⟨q, rfl⟩ := q
      refine (both_rounds ok (h.signs t) 6 q _ _ _ _ _).bind ?_
      rintro ⟨y, c', p⟩ ⟨y', _, _⟩ ⟨⟨⟩, ⟨z, rfl, rfl⟩ | ⟨o, o', v, rfl, rfl, -⟩⟩
      · exact both_pure rfl
      refine Both.bind (Q := fun a b => a.1 = b.1 ∧ BatchIs ρ t b.2 a.2) ?_ ?_
      · cases v
        exacts [both_pure ⟨rfl, e₁⟩, both_closing ok h e₁ _ _]
      rintro ⟨z, u₂⟩ ⟨_, r₂⟩ ⟨rfl, e₂⟩
      dsimp only
      split_ifs
      exacts [both_pure rfl, both_same fun _ => both_phases c n e₂ _]
theorem both_beyond {y y' c₁ p} (e : Flew (BatchIs ρ t) (y, c₁, p) (y', c₁, p)) (c n) :
    Both X.toTables (beyond ofModel t i (model k.K key) y c n) (beyond ofResult t i (code j₀) y' c n) Eq := by
  obtain ⟨-, ⟨z, rfl, rfl⟩ | ⟨o, o', _ | v, rfl, rfl, q⟩⟩ := e
  · exact both_pure rfl
  · exact both_broke
  refine (both_closing ok h q _ _).bind ?_
  rintro ⟨z, u⟩ ⟨_, r⟩ ⟨rfl, e⟩
  dsimp only
  split_ifs
  exacts [both_pure rfl, both_phases ok h c n e _]
end
theorem both_batch {a : ByteBlame.CorruptReply G} (h : CodeRef ρ X k j₀ a.key) {files S} {K : Size} (st : Sited k (.batch (List.toFinset S) a.key K) i)
    (olds : (Task.batch (List.toFinset S) a.key K).partyList = S) (fi : Filed k.K.key a files (X.hashed "cohort" [files.1])) (n) :
    Both X.toTables (batch ofModel i (model k.K a.key) a files S K n) (batch ofResult i (code j₀) a files S K n) Eq := by
  unfold batch
  dsimp only
  split_ifs with c
  any_goals exact both_throw _
  all_goals
    refine (both_drawn 64).bind ?_
    rintro nu _ ⟨rfl, hn⟩
    refine (both_drawn 64).bind ?_
    rintro dr _ ⟨rfl, hd⟩
    refine Both.call (h.batch a files S K i nu dr rfl st.ok st.batch st.least olds fi c hn hd) ?_
    rintro _ o o' - q
    cases q with
    | none => exact both_broke
    | @some x y q =>
      obtain ⟨s, task⟩ := x; obtain ⟨u, _⟩ := y; obtain ⟨q, rfl⟩ := q
      refine (both_rounds st.ok.1 (h.run _) 20 q _ _ _ _ _).bind ?_
      rintro ⟨y, c', p⟩ ⟨y', _, _⟩ f
      cases f.1
      exact (both_beyond st.ok.1 h f _ _).bind fun _ _ e => e ▸ both_refl _

variable {a : ByteBlame.CorruptReply G} {files : Bytes × Bytes} {K : ℕ}
def PlanIs (j₀ : Party G) (home K : ℕ) (P : plan.Plan × Option plan.Pick) (p : Selector G) : Prop :=
  Plan.Sound #(G.members home) (G.threshold home) K P.1 ∧ selector (partyAtPoint j₀ home) P.1 (P.2.elim [] fun k => Plan.partiesOf (partyAtPoint j₀ home) k.allowed.val) = p
theorem busy_card {ρ n t K} {σ : ℕ → Party G} (R : Committee G ρ n t σ) {P} (s : Plan.Sound n t K P) (A) :
    #(Plan.busy (Plan.amongL P.pairs.val (Plan.nums P.identified.val).toFinset)) ≤ #(busy ρ (selector σ P A)) := by
  have on (x) (m : x ∈ Plan.busy (Plan.amongL P.pairs.val (Plan.nums P.identified.val).toFinset)) : x ∈ Icc 1 n := by
    obtain ⟨p, u, w⟩ := List.countP_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) (mem_filter.1 m).2)
    have := s.pairs.1 p ((Plan.amongL_sublist _ _).subset u)
    have w := of_decide_eq_true w
    simp [Plan.edge] at w ⊢; omega
  refine card_le_card_of_injOn σ (fun x m => mem_filter.2 ⟨R.mem_on (on x m), (mem_filter.1 m).2.trans_le ?_⟩) (R.injOn.mono fun x m => on x m)
  simp only [selector, among, Plan.pairsOf, Plan.amongL, List.countP_filter]
  rw [List.countP_map]
  refine List.countP_mono_left fun p mp h => ?_
  obtain ⟨a, b, c⟩ := s.pairs.1 p mp
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq, Plan.edge, mem_insert, mem_singleton] at h ⊢
  refine ⟨h.1.imp (congrArg σ) (congrArg σ), decide_eq_true (disjoint_left.2 fun j mj u => ?_)⟩
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 u)
  have hy := s.named.1 y my
  refine disjoint_left.1 (of_decide_eq_true (by simpa using h.2)) (?_ : y.val ∈ ({p.1.val, p.2.val} : Finset ℕ)) (List.mem_toFinset.2 (List.mem_map_of_mem my))
  simp only [mem_insert, mem_singleton] at mj ⊢
  exact mj.imp (R.injOn (by simpa using hy) (by simp; omega)) (R.injOn (by simpa using hy) (by simp; omega))
theorem pick_code (ok : k.Ok) {home} (ne : (G.members home).Nonempty) {P p} (e : PlanIs j₀ home K P p) (z : Search G) : ∃ o P',
    (code j₀).pick P z = .ok (o.map fun k : plan.Pick => (nats k.parties.val, k.attempts.val), P', o.or P.2) ∧ Plan.Sound #(G.members home) (G.threshold home) K P' ∧
    (∀ k ∈ o, Plan.Given #(G.members home) K P' k) ∧ (P'.bounded = true → Plan.Hard #(G.members home) (G.threshold home) P') ∧
    ((P'.bounded = true ∧ o = none) ∨ (P'.bounded = false ∧
      ∃ z, p.pick home z = ((code j₀).read home (P', o.or P.2), o.map (Plan.partiesOf (partyAtPoint j₀ home) ·.parties.val)))) := by
  have R := committee_at ok j₀ ne
  have n128 := R.sizes.1
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (partiesOf_spec (l := List.range' 1 P.1.n.val) (fun x m => by
    rw [e.1.sizes.1] at m; simp at m; omega) (by rw [e.1.sizes.1]; simp; omega))
  rw [e.1.sizes.1] at hv
  have mem (s) : s ∈ nats v.val ↔ 1 ≤ s ∧ s ≤ #(G.members home) := by rw [hv]; simp; omega
  obtain ⟨⟨o, P'⟩, ep, s, g, ⟨A, eA, pk⟩, hd⟩ := spec_imp_exists (Plan.plan_meets.pick G home _ _ _ K P.1 _ v.deref R e.1
    fun s m => (mem _).1 (List.mem_map_of_mem (by simpa using m)))
  refine ⟨o, P', by simp only [code, ev, ep, Aeneas.Std.bind_tc_ok], s, g, hd, ?_⟩
  rw [e.2] at pk
  rcases pk.all (fun j m => by
    rw [R.on] at m
    obtain ⟨s, u, rfl⟩ := mem_image.1 m
    obtain ⟨b, w, rfl⟩ := List.mem_map.1 ((mem s).2 (mem_Icc.1 u))
    exact List.mem_toFinset.2 (List.mem_map_of_mem (by simpa using w))) with ⟨b, n, -⟩ | ⟨b, z, ez⟩
  · exact .inl ⟨b, by simpa using n⟩
  · refine .inr ⟨b, z, ez.trans (Prod.ext ?_ rfl)⟩
    cases o with
    | some x => rw [eA x rfl]; rfl
    | none =>
      have : A = p.allowed := by
        have u : (p.pick home z).1.allowed = p.allowed := by
          have := congrArg Prod.snd ez
          unfold Selector.pick at this ⊢; dsimp only at this ⊢
          generalize Option.filter _ _ = y at this ⊢
          cases y; · dsimp only [Option.elim]; split_ifs <;> rfl
          cases this
        rw [← u, ez]; rfl
      rw [this, ← e.2]; rfl
theorem both_life (ok : k.Ok) (h : CodeRef ρ X k j₀ a.key) (fi : Filed k.K.key a files (X.hashed "cohort" [files.1]))
    (hK : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K) : ∀ n P p S₀, PlanIs j₀ a.key.committee K P p →
    Both X.toTables (lifetime ofModel (model k.K a.key) (fun _ _ _ => throw Quit.broke) a files n (p, K, S₀))
      (lifetime ofResult (code j₀) (resumed k.K a files K) a files n P) Eq
  | 0, _, _, _, e => both_pure (congrArg (·, [], []) e.2.symm)
  | n + 1, P, p, S₀, e => by
    have R := committee_at ok j₀ fi.2.1
    erw [lifetime, lifetime]
    refine both_same fun a' => ?_
    obtain ⟨o, P', ep, s, g, hd, alt⟩ := pick_code ok fi.2.1 e a'.search
    have rd : (code j₀).read a.key.committee P = p := e.2
    rw [rd]
    conv => enter [3]; unfold round; dsimp only; rw [ep, ofResult_ok, pure_bind]
    simp only [rd]
    rcases alt with ⟨b, rfl⟩ | ⟨b, z', ez⟩
    · rw [if_pos (show (code j₀).bounded (P', _) = true from b), if_pos ⟨rfl, (hd b).1, (hd b).2.trans_le (busy_card R s _)⟩,
        show round ofModel (model k.K a.key) _ _ a files n (p, K, S₀) a'.search = resumed k.K a files K n p a'.search by unfold resumed round; rfl]
      exact both_refl _
    have seated (x) (m : x ∈ o) := points_parties R (g x m).indexed
    have gz : (code j₀).read a.key.committee (P', o.or P.2) = (p.pick a.key.committee z').1 ∧ (o.map fun k : plan.Pick => (nats k.parties.val, k.attempts.val)).map (·.1) =
        (p.pick a.key.committee z').2.map (·.map G.point) := by
      rw [ez]; refine ⟨rfl, ?_⟩
      cases o with
      | none => rfl
      | some x => exact congrArg some (seated x rfl).symm
    rw [if_neg (show ¬ (code j₀).bounded (P', o.or P.2) = true by simp [code, b]), if_neg (not_not.2 ⟨z', gz⟩)]
    split_ifs with gv
    swap; · exact both_other
    unfold round
    rw [show (model k.K a.key).pick (p, K, S₀) a'.search = pure _ from rfl]
    dsimp only
    erw [model_pure, pure_bind]
    have gives : (p.pick a.key.committee a'.search).1 = (p.pick a.key.committee a'.search).1 ∧
        ((p.pick a.key.committee a'.search).2.map fun S => (S.map G.point, if (p.pick a.key.committee a'.search).1.failed then 4 else K)).map (·.1) =
        (p.pick a.key.committee a'.search).2.map (·.map G.point) := ⟨rfl, by rw [Option.map_map]; rfl⟩
    simp only [model, Bool.false_eq_true, if_false]
    rw [if_neg (not_not.2 ⟨a'.search, gives⟩), if_neg (not_not.2 ⟨trivial, gives.2⟩)]
    have size := @Life.Paired.size G a.key.committee p
    have sorted := @Road.pick_sorted G p a.key.committee a'.search
    obtain ⟨p₁, o₁, e₁⟩ : ∃ p₁ o₁, p.pick a.key.committee a'.search = (p₁, o₁) := ⟨_, _, rfl⟩
    simp only [e₁] at gv ⊢
    rcases o₁ with _ | _ | ⟨i, S⟩
    · cases o <;> exact both_pure rfl
    · cases o <;> exact both_pure rfl
    have e2 : (p.pick a.key.committee a'.search).2 = some (i :: S) := by rw [e₁]
    obtain ⟨on, many⟩ := size (e.2 ▸ paired R e.1 _) e2
    obtain ⟨ep', es⟩ := gv
    rcases o with _ | x
    · cases es
    have ss : Plan.partiesOf (partyAtPoint j₀ a.key.committee) x.parties.val = i :: S := by
      refine map_inj_on (fun b m c m' => (ok.1.2 a.key.committee).1.injOn ?_ (on (List.mem_toFinset.2 m'))) ((seated x rfl).trans (Option.some.inj es))
      obtain ⟨u, w, rfl⟩ := List.mem_map.1 m
      exact R.at_home (mem_Icc.2 ((g x rfl).indexed u w))
    replace ep' : selector (partyAtPoint j₀ a.key.committee) P' (Plan.partiesOf (partyAtPoint j₀ a.key.committee) x.allowed.val) = p₁ := ep'
    have kk : x.attempts.val = if p₁.failed then 4 else K := by rw [(g x rfl).attempts, ← ep']; rfl
    have tok : (Task.batch (i :: S).toFinset a.key ((if p₁.failed then 4 else K : ℕ) : Size)).Ok :=
      ⟨on, ⟨i, by simp [Task.parties]⟩, many, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hK.1, hK.2.1, hK.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    obtain ⟨okw, -, -⟩ := Bound.widen_task e2 tok
    obtain ⟨hA, nd, upA, -⟩ := Bound.pick_prefix e2
    obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := a.key.committee) (p.pick a.key.committee a'.search).1 hA
    rw [e₁] at okw hA nd upA hWS hSA
    obtain ⟨⟨v, k', w'⟩, ew, w1, w2, w3, -, w5⟩ := spec_imp_exists (Plan.widens G a.key.committee _ _ _ K P' x R s (g x rfl))
    rw [ep', ss] at w1 w5
    have sv : Plan.Indexed #(G.members a.key.committee) v.val := fun y m => (g x rfl).allowed.1 y (w3.subset m)
    have wd (q : Selector G) (u : q.allowed = p₁.allowed) : q.widen a.key.committee (i :: S) = p₁.widen a.key.committee (i :: S) := by unfold Selector.widen; rw [u]
    simp only [Option.map_some, kk, Option.some_or, Option.getD_some]
    have cw : (code j₀).widen (P', some x) = .ok ((p₁.widen a.key.committee (i :: S)).1.map G.point, (p₁.widen a.key.committee (i :: S)).2) := by
      simp only [code, ew, Aeneas.Std.bind_tc_ok]
      dsimp only at w1 w5
      rw [← w1, points_parties R sv]; split_ifs at w5 ⊢ <;> rw [w5]
    rw [cw, ofResult_ok, pure_bind]
    erw [model_pure, pure_bind]
    generalize p₁.widen a.key.committee (i :: S) = sw at okw hWS hSA w1 wd ⊢
    obtain ⟨V, k₁, w₁⟩ := sw
    dsimp only at okw hWS hSA w1 ⊢
    rw [if_neg (not_not.2 rfl), if_neg (not_not.2 rfl)]
    have olds : (Task.batch V.toFinset a.key ⟨if p₁.failed then 4 else K, k₁, w₁⟩).partyList = V :=
      (List.toFinset_sort _ (nd.sublist hSA.sublist)).2 (upA.sublist hSA.sublist)
    refine (both_batch h ⟨ok, ⟨okw, rfl⟩, by rw [olds]; obtain ⟨_, rfl⟩ := hWS; rfl⟩ olds fi n).bind ?_
    rintro ⟨y, signed, r⟩ _ rfl
    have up : V.Pairwise (· < ·) := ((upA.sublist hSA.sublist).and (nd.sublist hSA.sublist)).imp fun u => lt_of_le_of_ne u.1 u.2
    have go (Q q) (eq : PlanIs j₀ a.key.committee K (Q, some x) q) (cl : Q.suspects = P'.suspects) : Both X.toTables (do
        let p ← y.elim (pure (q, K, i :: S)) fun y => ofModel ((model k.K a.key).note (q, K, i :: S) y)
        let x ← lifetime ofModel (model k.K a.key) (fun _ _ _ => throw Quit.broke) a files n p
        pure (x.1, (y.map fun y => (if y.misfit.isSome then i :: S else V, y)).toList ++ x.2.1, r ++ x.2.2)) (do
        let p ← y.elim (pure (Q, some x)) fun y => ofResult ((code j₀).note (Q, some x) y)
        let x ← lifetime ofResult (code j₀) (resumed k.K a files K) a files n p
        pure (x.1, (y.map fun y => (if y.misfit.isSome then i :: S else V, y)).toList ++ x.2.1, r ++ x.2.2)) Eq := by
      cases y with
      | none =>
        rw [Option.elim_none, Option.elim_none, pure_bind, pure_bind]
        exact (both_life ok h fi hK n _ q _ eq).bind fun _ _ u => both_pure (u ▸ rfl)
      | some y =>
        refine Both.call (R := fun P₂ p₂ => ∃ q₂, p₂ = (q₂, K, i :: S) ∧ PlanIs j₀ a.key.committee K P₂ q₂) ?_ ?_
        · have eV : (q.widen a.key.committee (i :: S)).1 = V := by rw [wd q (by rw [← eq.2, ← ep']; rfl)]
          show Ref _ _ (if Told.Fine y ((q.widen a.key.committee (i :: S)).1.map G.point) _ _ then pure (q.note _ _ (y.found (q.widen a.key.committee (i :: S)).1), _) else _) _
          rw [eV]
          split_ifs with fine
          swap; · exact ref_failure
          obtain ⟨P₂, e₂, u⟩ := spec_imp_exists (note_code R eq.1 sv (w1 ▸ up) w2 (cl ▸ (g x rfl).clear)
            (Plan.partiesOf (partyAtPoint j₀ a.key.committee) x.allowed.val) (by rw [w1, ss]; exact fine))
          refine ref_pure ?_
          have : (code j₀).note (Q, some x) y = .ok (P₂, some x) := by
            show (findingOf y >>= fun f => plan.Plan.note Q f >>= fun q => .ok (q, some x)) = _
            rw [← LawfulMonad.bind_assoc, e₂, Aeneas.Std.bind_tc_ok]; rfl
          rw [this]
          exact (spec_ok _).2 ⟨_, rfl, u.1, by rw [← eq.2]; exact u.2.trans (by rw [ss, w1]; rfl)⟩
        · rintro _ _ P₂ - ⟨q₂, rfl, u⟩
          exact (both_life ok h fi hK n P₂ q₂ _ u).bind fun _ _ u => both_pure (u ▸ rfl)
    cases signed
    · exact go P' p₁ ⟨s, ep'⟩ rfl
    · obtain ⟨s', cl, pl⟩ := Plan.after_pick Plan.plan_meets s ep' (Q := { P' with failed := false }) (.inr rfl)
      exact Both.call (R := fun Q q => Q = ({ P' with failed := false }, some x) ∧ q = ({ p₁ with failed := false }, K, i :: S))
        (ref_pure (by simp only [code, plan.Plan.signed, Aeneas.Std.bind_tc_ok, spec_ok, and_self])) (by rintro _ _ _ - ⟨rfl, rfl⟩; exact go _ _ ⟨s', pl⟩ cl)
theorem _root_.Refine.MoulinMajorityFull.Coordinator.coded_of (refs : CodeRefs) : CodedOnCode := fun G k X j₀ ok hw valid laws n => by
  have : Both X.toTables (drive ofModel (model k.K) (fun _ _ _ _ _ _ => throw Quit.broke) k.K.key n)
      (drive ofResult (fun _ => code j₀) (resumed k.K) k.K.key n) Eq := by
    rw [drive, drive]
    refine both_same fun a => ?_
    obtain ⟨ρ, h⟩ := refs G k X j₀ a.key ok hw valid laws
    split
    swap; · exact both_throw _
    rename_i roster report _
    refine both_eval (evals_hashAt _ _) ?_
    by_cases fi : Filed k.K.key a (roster, report) (X.hashed "cohort" [roster])
    swap; · rw [if_pos fi, if_pos fi]; exact both_throw _
    rw [if_neg (not_not.2 fi), if_neg (not_not.2 fi)]
    have R := committee_at ok j₀ fi.2.1
    have ht := ((ok.1.2 a.key.committee).2.2.resolve_left fi.2.1.ne_empty)
    have n128 := R.sizes.1
    generalize hK : (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) = K
    have hK : 4 ≤ K ∧ K ≤ 32 ∧ 4 ∣ K := by
      subst hK; split_ifs with m
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega
      · omega
    refine Both.call (R := fun P q => q = ({}, K, []) ∧ PlanIs j₀ a.key.committee K P {}) (ref_pure ?_) ?_
    · refine spec_bind (usizeOf_spec (by omega)) fun x ex => spec_bind (usizeOf_spec (by omega)) fun y ey =>
        spec_bind (usizeOf_spec (by omega)) fun z ez => ?_
      exact spec_bind (Plan.plan_meets.new G (partyAtPoint j₀ a.key.committee) x y z (by omega) (by omega) (by omega)) fun _ ⟨P, e, u⟩ =>
        e ▸ (spec_ok _).2 ⟨rfl, ex ▸ ey ▸ ez ▸ u.1, u.2.1⟩
    · rintro _ _ P - ⟨rfl, e⟩
      exact (both_life ok h fi hK n P _ _ e).map fun _ _ u => u ▸ rfl
  have := Along.bind (f := (.ret : _ → Play G _)) (g := .ret) (R' := fun _ => Eq) (this [] ([], ∅))
    (by rintro l ⟨_, _⟩ ⟨_, _⟩ - ⟨rfl, ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ <;> exact .ret rfl) (fun a u => ⟨a, rfl, u⟩) fun a u => ⟨a, rfl, u⟩
  have ret {α : Type} (p : Play G α) : p.bind .ret = p := bind_pure p
  rw [ret, ret] at this
  exact this.tracks
end Refine.MoulinMajorityFull.Coordinator.Cd
