import Graupel.Proof.Release.Clear
import Graupel.Proof.Resharing.CcaMain
import Graupel.Proof.Resharing.KeyNames
import Graupel.Proof.Resharing.KeyRows
import Graupel.Proof.Resharing.Release.Costs
import Graupel.Reshare.Release.Spec
open Common.Hop Graupel.Proof Graupel.Reshare.Out
/-! # Graupel across resharing at a true release: the count in the clear, and one capsule -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (onBelow)
open Graupel.Release (Sound serve_eq serve_leaves via_leaves)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
attribute [local irreducible] rings

/-! ## In the clear -/
def Well (table : Table) (c : Core E L) : Prop := c.table = table ∧ ∀ st ∈ c.held, st.secrets.table = table ∧ Sound st.secrets st
theorem step_well {table} {c : Core E L} (h : Well table c) (r) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Leaves (fun y => Well table y.2 ∧ ∀ st ∈ c.held, ∃ st' ∈ y.2.held, st'.secrets = st.secrets) (c.step r x) := by
  have same {c' : Core E L} (a : c'.table = c.table) (b : c'.held = c.held) :
      Well table c' ∧ ∀ st ∈ c.held, ∃ st' ∈ c'.held, st'.secrets = st.secrets :=
    ⟨⟨a.trans h.1, b ▸ h.2⟩, fun st m => ⟨st, b ▸ m, rfl⟩⟩
  unfold Core.step
  dsimp only
  split
  · exact same rfl rfl
  · cases held : c.held with
    | none => exact ⟨h, nofun⟩
    | some s =>
      refine Leaves.map _ (via_leaves _ (((h.2 s held).2.step ..).mono fun y u => ⟨⟨h.1, ?_⟩, ?_⟩))
      · rintro _ ⟨⟩; exact u.secrets ▸ ⟨(h.2 s held).1, u⟩
      · rintro _ ⟨⟩; exact ⟨_, rfl, u.secrets⟩
  · split_ifs; swap; · exact same rfl rfl
    cases c.role _; · exact same rfl rfl
    refine Text.leaves_then (P := fun y => y.2.table = c.table ∧ y.2.held = c.held) ?_ fun _ e => same e.1 e.2
    unfold greet
    iterate 4 refine leaves_bind (leaves_true _) fun _ _ => ?_
    exact ⟨rfl, rfl⟩
  · refine Text.leaves_then (P := fun y => Well table y.2 ∧ ∀ st ∈ c.held, ∃ st' ∈ y.2.held, st'.secrets = st.secrets) ?_ fun _ e => e
    unfold advance
    dsimp only
    split
    case h_6 =>
      split_ifs with ok; swap; · exact same rfl rfl
      iterate 3 refine leaves_bind (leaves_true _) fun _ _ => ?_
      refine leaves_map _ fun _ => ⟨⟨h.1, ?_⟩, fun st m => by rw [Option.isNone_iff_eq_none.1 ok.2.2.2] at m; cases m⟩
      rintro _ ⟨⟩; exact ⟨h.1, rfl, fun _ => trivial, nofun⟩
    all_goals repeat' first
      | exact same rfl rfl
      | refine leaves_map _ fun _ => same rfl rfl
      | split_ifs | refine leaves_bind (leaves_true _) fun _ _ => ?_
def Kept (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) (core : Seat L → Core E L) : Prop := (∀ s, Well κ.table (core s)) ∧
  ∀ j, ∃ st ∈ (core (0, j)).held, st.secrets.id = j ∧ st.secrets.share = ringElement κ.ok + ∑ k, point j ^ (k.val + 1) • a k
theorem stays {κ a} (x : Move (scheme F)) (g : Config (scheme F)) (h : Kept κ a fun s => (g.state s).1) :
    Leaves (fun r => Kept κ a fun s => (r.2.state s).1) ((model F).answer x g) := by
  cases x with
  | oracle z => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun c => c.1]; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer]
    split_ifs
    swap; · exact h
    intro c
    refine Leaves.bind (P := fun _ => True) (p := .ret c) trivial fun c _ => ?_
    let P (c : Core E L) := Well κ.table c ∧ ∀ st ∈ (g.state i).1.held, ∃ st' ∈ c.held, st'.secrets = st.secrets
    refine Leaves.bind (P := fun r : (_ × (scheme F).State) × _ => P r.1.2.1) (serve_leaves (P := fun r : _ × (scheme F).State => P r.2.1) _
      (via_leaves _ (Leaves.map _ (serve_leaves _ (step_well (h.1 i) run x) _))) _) ?_
    rintro ⟨⟨y, s⟩, z⟩ u
    have now : (fun j => (update g.state i s j).1) = update (fun j => (g.state j).1) i s.1 := funext fun j =>
      apply_update (fun _ (y : (scheme F).State) => y.1) g.state i s j
    suffices Kept κ a (update (fun j => (g.state j).1) i s.1) from (congrArg (Kept κ a) (Eq.trans (funext fun j => by
      by_cases e : j = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; exact congrArg Prod.fst (dif_neg e)) now)).mpr this
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases e : j = i
      · subst e; rw [update_self]; exact u.1
      · rw [update_of_ne e]; exact h.1 j
    · obtain ⟨st, m, rest⟩ := h.2 j
      by_cases e : (0, j) = i
      · subst e; rw [update_self]; obtain ⟨st', m', q⟩ := u.2 st m; exact ⟨st', m', q ▸ rest⟩
      · rw [update_of_ne e]; exact ⟨st, m, rest⟩
theorem Kept.standing {κ a} {core : Seat L → Core E L} (h : Kept κ a core) : Standing κ core :=
  ⟨⟨a, h.2⟩, fun i s held => ⟨((h.1 i).2 s held).1, fun run t rid view live told b k m => by
    obtain ⟨table, sound⟩ := (h.1 i).2 s held
    have now := sound.run run
    rw [told] at now
    obtain ⟨⟨α, made, passes⟩, good⟩ := now.2 b k m
    exact ⟨passes, good, α, table ▸ made⟩⟩⟩
theorem kept_start (κ : Keys) (a ek) : Kept κ a (cores F ek κ.table fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k) := by
  refine ⟨fun s => ⟨rfl, fun st m => ?_⟩, fun j => ⟨_, by simp only [cores]; exact if_pos trivial, rfl, rfl⟩⟩
  simp only [cores] at m
  split_ifs at m <;> cases m
  exact ⟨rfl, rfl, fun _ => trivial, nofun⟩
theorem same_entries {κ : Keys} (right : E.Right κ) (fits : Fits C) {core} (h : Standing κ core) (x r) :
    clearEntries F κ core x r = entries F core x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals rfl
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals rfl
  unfold clearEntries entries
  dsimp only
  cases held : (core i).held with
  | none => rfl
  | some s =>
  dsimp only [Option.elim]
  cases told : s.run run with
  | told t rid view live =>
    refine List.filterMap_congr fun b _ => ?_
    cases m : live b with
    | none => rfl
    | some k =>
      cases v' b with
      | none => rfl
      | some l =>
        obtain ⟨⟨a, dealt⟩, h⟩ := h
        obtain ⟨table, now⟩ := h i s held
        obtain ⟨passes, good, α₀, made⟩ := now _ _ _ _ _ told b k m
        have most := (fits.2 0).2
        have sum := Graupel.Release.phase_sum (state := fun j => (core (0, j)).held.getD s) (S := {j | j.val < L.t 0}) (c := a) (ok := κ.ok)
          (fits.2 0).1 (Fin.card_filter_val_lt.trans (min_eq_right (most.1.trans most.2))).ge fun j _ => by
            obtain ⟨st, e, rest⟩ := dealt j; rw [show (core (0, j)).held = some st from e]; exact rest
        have iff (α) (block : k.1.block = E.eval κ.table α) : Graupel.Release.Opens (fun j => (core (0, j)).held.getD s) {j | j.val < L.t 0}
            s.secrets b k l ↔ (let r := rejectionTest (generate (seedOf κ.sk) α) b.position k.2.2 κ.s κ.Γ; l = r.1 ∧ r.2 (rangeOf l)) := by
          have test := right.test α b.position k.2.2 s.secrets.id (block ▸ passes) good
          unfold Graupel.Release.Opens Graupel.Release.plaintext
          rw [sum, sum, table, block]
          exact Graupel.Release.reads_phase E κ test.1 (test.2 _)
        exact if_congr ⟨fun c => (iff α₀ made).2 (c α₀ made), fun o α' block' => (iff α' block').1 o⟩ rfl rfl
  | _ => rfl
theorem forge_eq : forge F C A = forgeWith F C A fun _ => entries F := by
  refine congrArg (Env.random Oracles.dist).Pr ?_
  simp only [scheme, dealt, Hop.via_bind, via_sample, Hop.via_pure, Text.then_assoc, Text.pure_then]
theorem near {e e'} {ε : ℝ} (h0 : 0 ≤ ε) (h : E.Correct ε) (same : ∀ κ a core, E.Right κ → Kept κ a core → e κ core = e' κ core) :
    forgeWith F C A e ≤ forgeWith F C A e' + ε := by
  let H := (Env.random Oracles.dist).answer
  let s₀ : (Env.random Oracles.dist).σ := fun _ => none
  let first : Prog Oracles Oracles.Ans _ := (rings L kem).via (·.elim) >>= fun k => (k, ·) <$> keyGen.via fun z => call (Sum.inl z)
  let μ := lawWith H first s₀
  have form (f : _ → Keys → Prog Oracles Oracles.Ans Prop) : (Env.random Oracles.dist).law ((rings L kem).via (·.elim) >>= fun k =>
      (keyGen.via fun z => call (Sum.inl z)) >>= f k) True = ∑' r, μ r * ((lawWith H (f r.1.1 r.1.2) r.2).map Prod.fst) True := by
    have e : (Env.random Oracles.dist).law (first >>= fun y => f y.1 y.2) = (lawWith H (first.bind fun y => f y.1 y.2) s₀).map Prod.fst :=
      PMF.pure_bind _ _
    rw [lawWith_bind, PMF.map_bind] at e
    rw [← PMF.bind_apply, ← e]
    simp only [first, Text.then_assoc, Text.map_then]
  have bad : ∑' r, μ r * (if ¬ E.Right r.1.2 then 1 else 0) ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) h
    have closed {α β : Type} (c : Closed α) (p : Prog Oracles Oracles.Ans β) :
        lazy Oracles.dist (c.via (·.elim) >>= fun _ => p) (fun _ => none) = lazy Oracles.dist p fun _ => none := by
      induction c with
      | ret => rfl
      | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_const ..)
      | ask e => exact e.elim
    have : keyGenDist = μ.map (·.1.2) := by
      have a : (μ.map Prod.fst).map Prod.snd = lazy Oracles.dist (Prod.snd <$> first) fun _ => none := by
        rw [lazy_map]; exact congrArg _ (Common.Channels.Quantum.lazy_eq_lawAns _ _ _).symm
      rw [PMF.map_comp] at a
      refine Eq.symm (a.trans ?_)
      simp only [first, Text.then_map, Text.map_twice, id_map', closed]
      exact Moment.tables.1 _ _ _ _ Oracles.Ans Oracle.dist Oracles.dist Sum.inl (fun _ => id) keyGen Sum.inl_injective fun _ => PMF.map_id _
    rw [this, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    by_cases u : E.Right r.1.2 <;> simp [Set.indicator, u]
  unfold forgeWith Env.Pr
  rw [← ENNReal.toReal_ofReal h0, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ?_
  rw [form, form]
  refine le_trans ?_ (add_le_add le_rfl bad)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases u : E.Right r.1.2
  swap; · rw [if_pos u]; exact (PMF.coe_le_one _ _).trans le_add_self
  refine le_add_right (le_of_eq (congrArg (fun p => ((lawWith H p r.2).map Prod.fst) True) (congrArg _ (funext fun a => congrArg (· >>= _) ?_))))
  exact serve_eq (I := fun g : Config (scheme F) × List (Entry L) => Kept r.1.2 a fun s => (g.1.state s).1)
    (fun x g k => by rw [same _ _ _ u k]) (fun x g k => Leaves.map _ (stays F x g.1 k)) _ _ (kept_start F ..)
theorem inPlay : InPlay := fun _ L _ F C => ⟨fun A e e' same => congrArg (Env.random Oracles.dist).Pr (congrArg _ (funext fun k =>
    congrArg _ (funext fun κ => congrArg _ (funext fun a => congrArg (· >>= _) (serve_eq
      (I := fun g : Config (scheme F) × List (Entry L) => Kept κ a fun s => (g.1.state s).1) (fun x g u => by rw [same _ _ u.standing])
      (fun x g u => Leaves.map _ (stays F x g.1 u)) _ _ (kept_start F ..)))))),
  fun _ _ fits right h => funext fun x => funext fun r => (same_entries F C right fits h x r).symm⟩
theorem inClear : InClear := fun _ _ _ F C A => ⟨forge_eq F C A, fun ε fits p r => by
  have e (κ a core) (u : Evaluator.Right _ κ) (k : Kept κ a core) := funext fun x => funext (same_entries F C u fits k.standing x)
  have := near F C A p r e; have := near F C A (e := fun _ => entries F) p r fun κ a c u k => (e κ a c u k).symm
  rw [forge_eq, abs_le]; constructor <;> linarith⟩
theorem clearBounds : ClearBounds := fun E L kem F C ε M fits pos right =>
  have step (A) := (sub_le_iff_le_add'.1 (abs_le.1 ((inClear E L kem F C A).2 ε fits pos right)).2)
  ⟨fun A qH b => by
    have := step A; have := unforgeable E L kem F C ε A qH M fits pos right b
    unfold bound at *; linarith, fun B q d h caps sends => (step _).trans ((add_le_add (quantumUnforgeable E L kem F C ε B q d h M fits pos right
      caps sends) le_rfl).trans (Graupel.Release.quantum_step _ _ _ _ _ (by unfold calls; positivity) pos))⟩

/-! ## One capsule -/
open Reshare.Keys in
theorem caller_sends (d : Option (Seat L)) (w : StoreCall L kem.CT → Bool)
    (hw : ∀ i a, (w (i, a)).toNat ≤ (isSendTo (E := E) d (.key a)).toNat) (x) : Law.Calls w (caller F C A x) (perRequest d * 2 ^ 32) := by
  unfold caller Layer.run
  refine calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_map.2 ?_)))
  refine Law.spends_of_calls (k := 0) (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
    fun y m hm => ?_
  refine Law.calls_bind.2 ((calls_budget (c := onBelow w) (fun g : Players F × List (Entry L) => perRequest d * (2 ^ 32 - requests g.1.log))
    (fun g => requests g.1.log ≤ 2 ^ 32) (fun y g i => Law.spends_map.2 (host_spends F C .opened d w hw y g.1 i)) _ _ _
    ((Keys.requests_start ..).trans_le (Nat.zero_le _)) ((congrArg (fun n => perRequest d * (2 ^ 32 - n)) (Keys.requests_start ..)).trans_le (by simpa using hm))).imp fun r m _ => ?_)
  exact Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
attribute [local irreducible] Law.Calls in
open Reshare.Keys in
theorem fromCca : FromCca := fun E L kem F C A => by
  refine ⟨fun x s => ?_, fun ρ cap keeps => ?_⟩
  · refine (calls_congr (c' := KemCall.encTo (some s)) fun y => ?_).2 (toKem_sends F C (some s) _ (fun y => ?_) x)
    · cases y
      · simp only [KemCall.encTo, KemCall.toward, Option.all_some]; exact decide_eq_decide.2 eq_comm
      · rfl
    by_cases c : s ∈ C
    · refine (calls_congr (c' := fun _ => false) ?_).2 (Law.calls_mono (Out.calls_none _) (Nat.zero_le _))
      rintro ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [sendTo]
      rintro rfl _; exact c
    · refine Law.calls_mono (caller_sends F C A (some s) _ (sendTo_le C _) y) ?_
      by_cases m : s.2.val < L.n s.1 <;> simp [perRequest, Member, most, m, c]
  have le : outer F C A ≤ outerCca F C A ρ cap := add_le_add_left (add_le_add_right (max_le (rungs_nonneg ..)
    (ladder L kem _ _ _ _ cap _ _ ρ.mean ρ.worst ρ.spread fun x => ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2
      (Law.calls_mono (toKem_sends F C none _ (caller_sends F C A none _ (sendTo_le C _)) x) (by norm_num [perRequest])),
      (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (Law.calls_mono (toKem_decs F C _ (caller_sends F C A none _
        fun i a => by cases a <;> simp [sendFrom, isSendTo] <;> exact Bool.toNat_le _) x) (by norm_num [perRequest])), keeps x⟩)) _) _
  exact ⟨le, fun _ _ _ _ => ⟨bound_outer le, quantumBound_outer le⟩⟩
open Reshare.Keys in
theorem caller_keeps (x) : Law.Calls keepCall (caller F C A x) (2 ^ 32) := by
  unfold caller Layer.run
  refine calls_aside _ (Law.calls_bind.2 (Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (k := 0)
    (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _) fun y m hm => ?_))))
  refine Law.calls_bind.2 ((calls_budget (c := onBelow keepCall)
    (fun g : Players F × List (Entry L) => 2 ^ 32 - requests g.1.log + ∑ s, pending (g.1.core s)) (fun g => requests g.1.log ≤ 2 ^ 32)
    (fun y g i => Law.spends_map.2 (host_keeps F C .opened y g.1 i)) _ _ _ ((Keys.requests_start ..).trans_le (Nat.zero_le _)) ?_).imp fun r m _ => ?_)
  · have none : ∑ s, pending (cores F x.1 y.1 y.2 s) = 0 := sum_eq_zero fun s _ => if_neg fun ⟨_, _, z⟩ => z rfl
    exact (congrArg₂ (2 ^ 32 - · + ·) (Keys.requests_start ..) none).trans_le hm
  · exact Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun z => calls_call _ (Nat.zero_le _)) (Nat.zero_le _)
open Reshare.Keys in
theorem caller_from (x) : Law.Calls (sendFrom C) (caller F C A x) (255 * 2 ^ 32) :=
  caller_sends F C A none _ (fun i a => by cases a <;> simp [sendFrom, isSendTo] <;> exact Bool.toNat_le _) x
attribute [local irreducible] Law.Calls Keys.Few Reshare.Solver.Names in
open Reshare.Keys Reshare.Solver in
theorem keys_named (level) : Reshare.Solver.Names Prod.fst ((toPrf F C level).run (caller F C A) ()) ∅ (keysAt L level) := by
  have sends := caller_from F C A; have keeps := caller_keeps F C A
  generalize caller F C A = B at sends keeps
  refine few_aside _ _ _ _ _ (.mono (empty_subset (setUp level)) ?_)
  have room : #(setUp (L := L) (CT := kem.CT) level) + 0 + perSend level * (255 * 2 ^ 32) + perKeep level * 2 ^ 32 ≤ keysAt L level := by
    unfold setUp perSend perKeep
    rcases level with _ | _ | _ | _ | _ | _ | _ | n
    case succ.zero =>
      have := (card_union_le (univ.image fun p : Party × Party => (.dealt p.1 p.2 : Name L kem.CT)) (univ.image .hk)).trans
        (add_le_add card_image_le card_image_le)
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
      show #(_ ∪ _) + 0 + 0 * _ + 0 * _ ≤ 2 ^ 14 + 128 * (L.last + 1)
      omega
    all_goals simp [keysAt]
  refine Held.few (P := fun y => ∃ k, y = (issued C k, k, .start C level k.2)) (Held.map (P := fun _ => True) ?_ fun k _ => ⟨k, rfl⟩)
    (by omega) ?_
  · unfold closed
    induction rings L kem with
    | ret => trivial
    | draw q f ih => exact fun b _ => ih b
    | ask e => exact e.elim
  rintro _ ⟨k, rfl⟩
  refine few_serve (a := perSend level) (a' := perKeep level) (fun t K => Known level C t.2 K) (fun t => slots level C t.2) (fun x t K i =>
    (vault_names level C F t.1 x t.2 K i).map (f := fun y => (y.1, t.1, y.2)) fun _ z => z) _ _ _ _ _ _ (sends _) (keeps _) (known_start level C _) (le_of_eq_of_le ?_ room)
  simp [slots, filled, Vault.start]
attribute [local irreducible] Law.Calls toCca Reshare.Solver.Names Proof.Whole.Costs in
open Reshare.Keys in
theorem rows : Rows := fun E L kem F C => by
  have run (A : Adversary F) (s j) : (cca F C s j).run A = (toCca s j).run (kemCaller F C A) := (composes ..).trans (composes ..)
  have decs (A : Adversary F) (y) : Law.Calls KemCall.isDec (kemCaller F C A y) (2 ^ 40) :=
    Law.calls_mono (toKem_decs F C _ (caller_from F C A) y) (by norm_num)
  have asks (A : Adversary F) (s j x) : Asks ((cca F C s j).run A x) (2 ^ 40) := by rw [run]; exact toCca_asks s j (decs A) x
  refine ⟨fun A => ⟨fun x => ⟨(calls_congr (c' := KemCall.encTo none) fun y => by cases y <;> rfl).2 (Law.calls_mono
      (toKem_sends F C none _ (caller_sends F C A none _ (sendTo_le C _)) x) (by norm_num [perRequest])),
    (calls_congr (c' := KemCall.isDec) fun y => by cases y <;> rfl).2 (decs A x)⟩, fun level => Solver.run_prf F C A level ▸ keys_named F C A level,
    fun s j => ⟨run A s j, asks A s j⟩⟩, fun B q d h M s j caps' sends a => ?_⟩
  have t : Graupel.Solver.Counted (cca F C s j) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Solver.profile_noting F C _, rfl⟩, ((Solver.pays_noting F C).comp ((pays_toKem F C).comp (pays_toCca (d := 1) (p := 0) s j))).own
      (k := 2 ^ 15) sends (fun x hx => by simp [hx]) (by rintro (_ | _); exacts [le_rfl, Bool.toNat_le _]) (by omega)⟩
  exact t.row caps' (by omega) (asks _ s j) a
end Graupel.Reshare.Release
