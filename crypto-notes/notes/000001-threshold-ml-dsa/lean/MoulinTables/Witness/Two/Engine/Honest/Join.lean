import MoulinTables.Witness.Two.Engine.Honest.Plan
import MoulinTables.Witness.Two.Wire.Rows
import MoulinTables.Witness.Shares
import MoulinTables.Witness.Key
import MoulinTables.Proof.Shifts
import MoulinCores.Witness.Engine.Honest.Claims

/-! # Honest runs around the engine in two rounds: the parts joined -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores (Valid commitment)
open MoulinCores.Run.Honest (Meet host answered mem_aside hash_full mem_unif)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {N : ℕ} {H : Bytes → Out} {g : (z : Wire.Table F.R) → z.Val}

/-! ## From fixed functions to random oracles -/
theorem law_full (z : Wire.Table F.R) : g z ∈ z.law.support := by
  rcases z with (_ | _ | _ | _ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ <;> exact PMF.mem_support_uniformOfFintype _
/-- A signature under fixed functions beside the engine is a possible result beside random oracles. -/
theorem mem_signingOn {Q Z β τ : Type} {A : Q → Type} {B : Z → Type} {E : Ports F ∅ C' Q A Z β B} {h : (z : Q) → τ → PMF (A z × τ)}
    {P : F.Player ∅ C' Z β B (Option Sig)} {key υ msg u} (hk : key ∈ (ideal Stock.key).support) {r σ}
    (hr : r ∈ (lawWith (stepOn N H g E h key υ) P ({}, u)).support) (e : r.1 = some σ) (hv : Valid H key.pub.pk msg σ)
    (hs : msg ∈ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith h (signingOn N E P msg) u).support := by
  have eq {α : Type} (m : F.Code Q A α) : (m.via (answered g)).via (answered (V' := fun _ => Out) H) = plainOn H g m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (g := g) law_full _ ?_
  rw [← lawWith_via, eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨υ, mem_unif _, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, via_accepts', Frame.hashed, via_call, accepts, verify_fixed, pure_bind, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)
theorem pos_of_host {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile} {M} {hash} {m : Prog G.Both (Both.Ans G) Prop} {t f}
    (h : (True, f) ∈ (lawWith (host X M hash) m ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩).support) : 0 < (func X M).Pr m := by
  set f₀ : G.Func := ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
      fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩
  let k : (c : G.Both) → _ → Prog _ (Setting.Hash.Ans _) (Both.Ans _ c × _) := fun | .inl c => user X c | .inr c => adversary M c
  have two : (True, f) ∈ (lazy (Setting.Hash.law _) (m.serve k f₀) fun _ => none).support := by
    refine MoulinCores.Witness.lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [MoulinCores.Wire.Witness.Run.fixed_serve]
    convert h using 3
    funext x s
    cases x <;> rfl
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨u, hu, eu⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_bind_iff ..).2 ⟨(f₀, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨u, ?_, congrArg Prod.fst eu⟩⟩
  have : (func X M).answer = Common.under G.oracle.answer k := by
    funext x s; cases x <;> rfl
  rw [this]; exact hu
theorem real_of_fixed {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile} {hash hid u} {A : Prog G.Call (Setting.Call.Ans _) Prop}
    (h : (True, u) ∈ (lawWith (fun z u => fixed hash (engine X z u)) A (Real.first hid)).support) : 0 < (real X).Pr A := by
  have two : (True, u) ∈ (lazy (Setting.Hash.law _) (A.serve (engine X) (Real.first hid)) fun _ => none).support := by
    refine MoulinCores.Witness.lazy_of_fixed _ (hash_full hash) (fun _ _ e => by simp at e) ?_
    rw [MoulinCores.Wire.Witness.Run.fixed_serve]
    exact h
  erw [lazy_eq_lawWith, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at two
  obtain ⟨x, hx, e⟩ := two
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨(Real.first hid, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨hid, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, (PMF.mem_support_map_iff ..).2 ⟨x, hx, congrArg Prod.fst e⟩⟩
theorem exists_key : ∃ key ∈ (ideal Stock.key).support, size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2 := by
  obtain ⟨s, hs, ht⟩ : ∃ s ∈ Stock.key.support, KeyTest s := by
    by_contra! z
    have := MoulinTables.Witness.keysPass
    rw [← mean_ind, (mean_ind_eq_zero _ _).2 z, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    norm_num at this
  refine ⟨(0, s), ?_, (Stock.key_short hs).1, (Stock.key_short hs).2, ht⟩
  simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, mem_unif _, s, hs, rfl⟩

/-! ## The run on the functionality -/
variable {X : F.Rules ∅ C'} {k r : ℕ} {ε : ℝ} {S : Finset p.Party} {d : F.Dg} {msg : Bytes} {key : Key} {a : F.Index} {terms : List (Vec 6 Fq)}
theorem Fit.ready (fit : Fit X k N ε S key a) (u n) : Ready' F.R C'.1 S N ε key n (vaultOf C' u key a n fun _ => none) terms :=
  ⟨fit.1.profile, fit.1.rings, C'.2, fit.1.frame.panels, fit.2.2.2.1, fit.2.2.2.2.1, fit.2.2.2.2.2.1,
    fun b hb => by simp only [vaultOf, update_of_ne hb], rfl⟩
/-- After the batch the run has the distribution of the run in the game on messages, on the true values. -/
theorem after_batch (gi : Gives) (sl : SameLaw) (sv : Serving) (fit : Fit X k N ε S key a) {hash υ t n s} (pre : Prepared X key υ hash t d a n s) (f) : ∃ salt,
    let rid : F.Dg := hash (.name (.inl (order salt))); let u := streamsOf C' (t rid) (υ rid)
    n = F.name rid a ∧ (lawWith (step X N H g key υ hash) ((ending terms n F.R C'.1 N r S key.pub msg).via (lateOn _ _)) (s, f)).map
        (fun z => (z.1, z.2.1.desk, z.2.1.shifts)) = (lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) (ending terms n F.R C'.1 N r S key.pub msg)
        ({ book := filled n p key.pub }, vaultOf C' u key a n fun _ => none)).map fun z => (z.1, z.2.1, z.2.2.shifts) := by
  obtain ⟨salt, h, named, rfl, fair, str, sf, desk, mine⟩ := pre
  refine ⟨salt, rfl, ?_⟩
  rw [← desk]
  exact sl p F C' N ε H g _ _ _ _ _ _ _ _ _ _ key υ s f _ _ _ fit.1.profile fit.1.rings (fun _ => rfl) (fun _ => rfl)
    (fun l => by rw [keysOf, if_pos rfl]) desk sf (fun j hj => by
      rw [mine j hj, ← str]
      exact gi p F C' _ salt key h named _ d j a g _ _ _ fit.1.frame fair fit.2.1 fit.2.2.1 str)
    (sv p F.R C'.1 S N r ε H g key msg _ _ terms (fit.ready h.t _)).1
/-- Tables with the true keys keep the locks shut, if the true keys are those of the first tables. -/
theorem wide_keys {u : F.Streams} {n} (keys : Keyed C' u a (g (.coinKeys n)) (g (.keys n)) (g (.deltas (F.R.batch n)))) {B : Book p}
    (w : Wide ∅ C'.1 g B) : Wide ∅ C'.1 (keysOf g u a n) B := by
  have side (m l) : ((Clerk.hiddenAt (keysOf g u a n) m).1 l).2.2 = ((Clerk.hiddenAt g m).1 l).2.2 := by
    simp only [Clerk.hiddenAt, keysOf]; split_ifs <;> rfl
  have seeds (m l) : Named.seeds C'.1 {} (Clerk.hiddenAt (keysOf g u a n) m) l = Named.seeds C'.1 {} (Clerk.hiddenAt g m) l := by
    simp only [Named.seeds, Clerk.hiddenAt, keysOf]
    split_ifs with c e
    · rfl
    · subst e; exact Prod.ext ((keys l).1 c).1 ((keys l).1 c).2.1
    · rfl
  have at' (m l b) : Named.seedAt C'.1 {} (Clerk.hiddenAt (keysOf g u a n) m) l b = Named.seedAt C'.1 {} (Clerk.hiddenAt g m) l b := by
    simp only [Named.seedAt, seeds]
  have rho (m i l b) : Named.rho ∅ C'.1 {} (Clerk.hiddenAt (keysOf g u a n) m) i l b = Named.rho ∅ C'.1 {} (Clerk.hiddenAt g m) i l b := by
    simp only [Named.rho, at', side]
  have hs (z) : keysOf g u a n (.hash z) = g (.hash z) := rfl
  have wr (m l) : wrong ∅ C'.1 (keysOf g u a n) m l = wrong ∅ C'.1 g m l := by
    funext i; simp only [wrong, rho, hs]; rw [at', at']
  have bu (m l b) : Named.bunch ∅ C'.1 {} (Clerk.hiddenAt (keysOf g u a n) m) m l b = Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g m) m l b := by
    funext i; simp only [Named.bunch, rho]
  intro l v hv i hi hS
  have := w l v hv i hi hS
  dsimp only at this ⊢
  refine this.trans_eq (congrArg (fun Z => size (centred (decode (R := F.R) ∅ v.list.signers Z))) (funext fun j => ?_))
  rw [wr, bu]; rfl
/-- Oracles and streams at which the steps after the batch meet all tests, or show a refusal. -/
theorem point (wa : Wanted) (me : Meets) (fit : Fit X k N ε S key a) (len : terms.length + 1 = p.T₂) (h2 : size key.2.2 ≤ 4) (rk : p.rank = Moulin.ranked)
    (hr : 11 ≤ r) (hT : p.T₂ ≤ 25) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) (pass : Bool) (n : Name) :
    ∃ (g : (z : Wire.Table F.R) → z.Val) (t : _) (υ : _), let u := streamsOf C' t υ; let V := vaultOf C' u key a n fun _ => none
      (attemptOf C' u key.2 a).reply = 0 ∧ (∀ B, Wide ∅ C'.1 (keysOf g u a n) B) ∧
      ∃ e ∈ (lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) (ending terms n F.R C'.1 N r S key.pub msg) ({ book := filled n p key.pub }, V)).support,
        let W := vaultOf C' u key a n e.2.2.shifts; let l := listAt n S msg e.1.1.2
        size (centred (e.1.1.1.1 + (V.attempts n).mask)) < 2 ^ 20 - 196 ∧ if pass then
          (∃ x ∈ e.1.2, Met H key W l (digitError r p.T₂) (List.replicate (n + 1) e.1.1.1) x) ∧ msg ∈ e.2.1.book.signed else Refused H key W l := by
  have ft := fit_sampleInBall _ hc
  obtain ⟨g, wide⟩ := wide_met (C := ∅) fit.1.rings (empty_subset _) C'.2
  obtain ⟨t, υ, zm, zr, ps, keys⟩ := wa p F C' key _ a (g (.coinKeys n)) (g (.keys n)) (g (.deltas (F.R.batch n))) pass fit.1.profile fit.1.frame ft
    (shifts _ _ fit.2.2.2.2.2.1 h2 fit.2.2.2.2.2.2 ft)
  have at' : (vaultOf C' (streamsOf C' t υ) key a n fun _ => none).attempts n = attemptOf C' (streamsOf C' t υ) key.2 a := update_self ..
  exact ⟨g, t, υ, zr, fun B => wide_keys keys (wide B), me p F.R C'.1 S N r ε H _ key msg n _ terms pass (fit.ready _ n) len rk hr hT h2 hc
    (fun B => wide_keys keys (wide B)) (at' ▸ zm) fun w => by rw [Vault.Passes]; dsimp only; rw [at']; exact ps⟩

theorem signsWhen_of (pr : Prepares) (gi : Gives) (sl : SameLaw) (sv : Serving) : SignsWhenOnRuns := by
  intro p F C' X k N r ε S d msg H g hash key υ t a terms fit len e he
  obtain ⟨⟨o, s, f⟩, hx, he⟩ := mem_lawWith_seq.1 he
  obtain ⟨n, eo, pre⟩ := pr p F C' X N H g hash key υ d t a true fit.1.frame fit.1.rules fit.2.2.2.2.2.2 fit.2.1 _ hx
  dsimp only at eo pre he
  subst eo
  obtain ⟨salt, rfl, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) gi sl sv fit pre f
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 he
  obtain ⟨z, hz, ez⟩ := (PMF.mem_support_map_iff ..).1 (law ▸ (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)
  obtain ⟨e₁, e₂, e₃⟩ : z.1 = y.1 ∧ z.2.1 = y.2.1.desk ∧ z.2.2.shifts = y.2.1.shifts := by simpa only [Prod.mk.injEq] using ez
  refine ⟨_, _, rfl, fun ok => ?_⟩
  have := (sv p F.R C'.1 S N r ε H _ key msg _ _ terms (fit.ready _ _)).2.2 len z hz (e₁ ▸ ok.1) (e₂ ▸ ok.2)
  rw [e₁, e₂, e₃] at this
  exact this
theorem afterBatch_of (pr : Prepares) (gi : Gives) (sl : SameLaw) (sv : Serving) : AfterBatch := by
  intro p F C' X k N r ε S d msg H g hash key υ t a terms fit ⟨o, s, f⟩ hx
  obtain ⟨n, eo, pre⟩ := pr p F C' X N H g hash key υ d t a true fit.1.frame fit.1.rules fit.2.2.2.2.2.2 fit.2.1 _ hx
  dsimp only at eo pre
  obtain ⟨salt, rfl, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) gi sl sv fit pre f
  refine ⟨_, eo, law, ?_⟩
  dsimp only
  rw [law, PMF.map_comp]
  exact (sv p F.R C'.1 S N r ε H _ key msg _ _ terms (fit.ready _ _)).2.1
theorem testsMet_of (pr : Prepares) (gi : Gives) (wa : Wanted) (sl : SameLaw) (sv : Serving) (me : Meets) : TestsMet := by
  intro p F C' X k N r ε S d msg key a terms rid H fit len h2 rk hr hT hc pass
  obtain ⟨g, t, υ, -, wide, z, hz, tame, met⟩ := point wa me fit len h2 rk hr hT hc pass (F.name rid a)
  let hash : (z : (F.setting ∅ C').Hash) → Setting.Hash.Ans _ z := fun | .name _ => rid | z => (Setting.Hash.law _ z).support_nonempty.some
  obtain ⟨⟨o, s, f⟩, hx, n, eo, pre⟩ := pr p F C' X N H g hash key (fun _ => υ) d (fun _ => t) a false fit.1.frame fit.1.rules fit.2.2.2.2.2.2 fit.2.1
  dsimp only at eo pre
  subst eo
  obtain ⟨salt, en, law⟩ := after_batch (H := H) (g := g) (r := r) (msg := msg) (terms := terms) gi sl sv fit pre f
  obtain rfl : n = F.name rid a := en
  obtain ⟨y, hy, ey⟩ := (PMF.mem_support_map_iff ..).1 (law.symm ▸ (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩)
  obtain ⟨e₁, e₂, e₃⟩ : y.1 = z.1 ∧ y.2.1.desk = z.2.1 ∧ y.2.1.shifts = z.2.2.shifts := by simpa only [Prod.mk.injEq] using ey
  refine ⟨g, hash, fun _ => υ, fun _ => t, (some (_, y.1), y.2), mem_lawWith_seq.2 ⟨_, hx, mem_lawWith_map.2 ⟨y, hy, rfl⟩⟩, ⟨_, rfl⟩, rid, y.1, rfl, ?_⟩
  dsimp only
  rw [e₁, e₂, e₃]
  exact ⟨⟨tame, wide _⟩, met⟩
theorem signsOnRuns_of (te : TestsMet) : SignsOnRuns := by
  intro p F C' X k N r ε S d msg terms J most sl hS cS hN rk hr hT len
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  obtain ⟨g, hash, υ, t, e, he, -, rid, o, eo, -, ⟨x, hx, -, -, _, _, _, -, -, -, sg, val⟩, signed⟩ := te p F C' X k N r ε S d msg key ⟨0, most⟩ terms d
    (fun _ => MoulinTables.Witness.answer) ⟨J, rfl, sl, ⟨hS, cS⟩, hN, h1, ht⟩ len h2 rk hr hT MoulinTables.Witness.answer_admitted.2 true
  exact pos_of_host (mem_signingOn (r := (e.1.sig, e.2)) hkey (mem_lawWith_map.2 ⟨e, he, rfl⟩)
    (by rw [eo, Outcome'.sig, Option.bind_some, show o.2 = some x from hx]; exact sg) val signed)
theorem signsOnEngine_of (wa : Wanted) (re : Reaches) (sv : Serving) (me : Meets) (ma : Mails) : SignsOnEngine := by
  intro p F C' X k N r ε S d msg terms write lead back J big most sl hS cS hN rk hr hT len lay rd bk
  obtain ⟨key, hkey, h1, h2, ht⟩ := exists_key
  let H : Bytes → Out := fun _ => MoulinTables.Witness.answer
  let a : F.Index := ⟨0, most⟩
  have fit : Fit X k N ε S key a := ⟨J, rfl, sl, ⟨hS, cS⟩, hN, h1, ht⟩
  obtain ⟨g, t, υ, zr, -, z, hz, -, ⟨x, hx, -, -, _, _, _, -, -, -, sg, val⟩, signed⟩ :=
    point (H := H) (msg := msg) wa me fit len h2 rk hr hT MoulinTables.Witness.answer_admitted.2 true (F.name d a)
  obtain ⟨hash, hid, s, w, Y, run, sf, desk, holds⟩ := ma p F C' X k N ε H g key d d write lead back a t υ J big rfl sl ht lay rd bk zr
  obtain ⟨g', mir⟩ := re p F C' N ε H _ _ _ _ _ _ _ _ (F.mailPorts ∅ C') (fun z u => fixed hash (engine X.profile z u)) key (fun _ => υ) s w _ _ _ Y
    J.profile J.rings desk sf holds (sv p F.R C'.1 S N r ε H g key msg _ _ terms (fit.ready (streamsOf C' t υ) _)).1
  obtain ⟨e', he', a₁, a₂⟩ := mir z (desk ▸ hz)
  refine real_of_fixed (mem_signingOn (g := g') (υ := fun _ => υ) (r := (Outcome'.sig (some (_, e'.1)), e'.2)) hkey
    (mem_lawWith_map.2 ⟨(some (_, e'.1), e'.2), mem_lawWith_seq.2 ⟨_, run g', mem_lawWith_map.2 ⟨e', he', rfl⟩⟩, rfl⟩) ?_ val (a₂ ▸ signed))
  rw [Outcome'.sig, Option.bind_some, a₁, show z.1.2 = some x from hx]; exact sg

end MoulinTables.Two.Run.Honest
