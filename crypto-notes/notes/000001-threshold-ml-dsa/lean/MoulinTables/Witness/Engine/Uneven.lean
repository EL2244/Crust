import MoulinTables.Statement.Engine.Opened
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Setup.Witness.Serves
import SeedEngine.Keyed.Proof.Eager

/-! # Control: streams that are read far from uniform

On four holders, the answer of `F` under a seed holds the values and a number below `2^66`. Programs read the values if the number is zero, and else a fixed value. The
environment admits a set-up, has a salt drawn, hashes a request and asks `F` under a seed that it named. In the ideal world the number is rarely zero. Behind the layer it is
zero unless the uniform value is the fixed one. -/
noncomputable section
namespace MoulinTables.Opened.Witness.Uneven
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Proof
open SeedEngine.Witness (Small.G)
open GyreHelped.Links (Key Digest)
open scoped ENNReal

/-- What the clerk notes at the admission. -/
def named {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} (T : Setup.Setting.Serves G S.short P) (F : P.Dg → S.short.Fn)
    (g : S.long.Streams) (x : P.Dg) (v : (P.S → P.K) × P.Streams) (s : G.Sim) (hid : P.S → P.K) : G.Sim × Option S.short.Named :=
  let k := Setup.Setting.naming T F x v hid
  let t (p : G.Program) := Answers.table fun u => S.read p u (Specified.given {G.plus} (Classical.arbitrary _) (Classical.arbitrary _) g k (.inl u))
  ({ s with known := some t }, some k)
theorem clerk_fix {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {T : Setup.Setting.Serves G S.short P} {X I M B RB opens}
    {Z : P.Simulator B RB} {F g x v z} {f : P.Func} (nm : f.named x = some v) (d s) : clerk T X I M opens Z F g (.inr (.fix x)) ((z, f), (d, s), none) =
      (call (R := Two Ask.Ans Own.Ans) (.inr (.inl (.inl x))) >>= fun hid =>
        (·, (z, f), (d, (named T F g x v s hid).1), (named T F g x v s hid).2) <$> ask (.admit x (seeds T v.1 hid))) := by
  simp only [clerk, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [nm]; rfl
@[reducible] def none' : Reach Unit := ⟨0, nofun, nofun⟩
@[reducible] def Y : Hashing Small.G := { Page := Unit, No := Unit, first := none', join := .ofUnique _ _, Fresh := Unit, Beside := Unit }
/-- The reading. -/
def read : (u : Small.G.Use) → Use.Ans Small.G u × Fin (2 ^ 66) → Use.Ans Small.G u
  | .seed .., w => if w.2 = 0 then w.1 else (0, w.1.2)
  | _, w => w.1
@[reducible] def S : Streaming Y where
  Key := Key
  Other := Empty
  reach _ := none'
  Plain | .inl u => Use.Ans Small.G u × Fin (2 ^ 66) | .inr x => x.elim
  plain | .inl _ => inferInstance | .inr x => x.elim
  plain' | .inl _ => inferInstance | .inr x => x.elim
  read _ u w := read u w.2
  seeds _ h := absurd rfl h
@[reducible] def P : Setup.Setting := under Small.G S.short (0 : Fin 4) Key (fun _ => 0) (fun _ => 0) fun _ => 0
def T : Setup.Setting.Serves Small.G S.short P := serves (.refl _)
@[reducible] def X : Small.G.Profile := SeedEngine.Witness.Small.profile fun _ => SeedEngine.Witness.Small.inputProgram
def I : Intake Small.G := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩
/-- A set with an honest member. The corrupt holder has its seed. -/
def U : Small.G.Sets := ⟨{1}, rfl⟩
theorem known : U ≠ Small.G.plus := fun x => absurd (congrArg Subtype.val x) (by decide : ({1} : Finset (Fin 4)) ≠ {0})
def t₀ : P.Streams := fun _ _ y => Classical.choice (P.out' y)
/-- The three honest holders start and join one name, and holder 1 stores zero keys. -/
def enter : List (Direct P) :=
  [.inl ((1 : Fin 4), (1 : Fin 4), ()), .inl ((2 : Fin 4), (2 : Fin 4), ()), .inl ((3 : Fin 4), (3 : Fin 4), ()),
    .inr (.join (1 : Fin 4) 0), .inr (.join (2 : Fin 4) 0), .inr (.join (3 : Fin 4) 0), .inr (.store (1 : Fin 4) 0 t₀)]
theorem entered : (enter.foldl (fun s c => Promise.next (direct c) s) (Specified.blank P)).kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ P.corrupt := notMem_singleton.2 h
  simp only [enter, List.foldl, Specified.blank]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := P) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := P) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := P) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp)]
  · refine kept_store (by simp) (by simp) rfl fun j _ h => ⟨j, ?_⟩
    have : j ≠ 0 := notMem_singleton.1 h
    fin_cases j <;> simp at this ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

abbrev Out' := Outer S P (Direct P)
def put (c : Out') : Caller S P (Direct P) (fun _ => Unit) (c.Ans fun _ => Unit) := call (R := Outer.Ans fun _ => Unit) c
def x₀ : SeedEngine.Witness.Small.Name := ⟨false, fun _ => default, default, default, false⟩
/-- The label of the seed under a name. -/
abbrev at' (rid : Small.G.Dg) : P.Dg × S.short.Key × S.short.Label := (0, (0 : Key), .inl (.seed rid U))
/-- The number is not zero. -/
def Off (rid : Small.G.Dg) (a : S.short.Ans (at' rid).2.2) : Prop := a.2.2 ≠ 0
/-- The calls after the set-up. -/
def last : Caller S P (Direct P) (fun _ => Unit) Prop := do
  let _ ← put (.inl (.inr (.admit (1 : Fin 4) (1 : Fin 4))))
  let _ ← put (.inl (.inr (.draw (1 : Fin 4) fun _ => ())))
  let rid : Small.G.Dg ← put (.inl (.inr (.hash (.inl x₀))))
  Off rid <$> put (.inr (at' rid))
/-- The environment. -/
def A : List (Direct P) → Caller S P (Direct P) (fun _ => Unit) Prop
  | [] => last
  | c :: l => put (.inl (.inl (.inl c))) >>= fun _ => A l

variable (F : P.Dg → S.short.Fn) (g : S.long.Streams)
abbrev H := host T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) F g
theorem host_told (c : Direct P) (t f e n) : H F g (.inl (.inl (.inl c))) ((t, ((), f), e), n) = pure ((), (t, ((), Promise.next (direct c) f), e), n) := by
  rcases c with c | _ | _ <;> rfl
theorem serve_A (l : List (Direct P)) (t f e n) : (A l).serve (H F g) ((t, ((), f), e), n) =
    last.serve (H F g) ((t, ((), l.foldl (fun s c => Promise.next (direct c) s) f), e), n) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => rw [A, serve_seq, put, serve_call, host_told, pure_bind]; exact ih _

abbrev Low := Prog (Opened.Late Small.G ⊕ Own Y P) (Two Late.Ans Own.Ans)
def own : Low (P.S → P.K) := call (R := Two Late.Ans Own.Ans) (.inr (.inl (.inl (0 : P.Dg))))
def up (c : Opened.Late Small.G) : Low c.Ans := call (R := Two Late.Ans Own.Ans) (.inl c)
theorem seed_zero (hid) : seeds (S := S) T 0 hid U = 0 := by
  rw [seeds, if_neg fun h => h (0 : Fin 4) (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))) (mem_singleton_self _)]; rfl
theorem host_admit {f : P.Func} (k : f.kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀)) (d s n) : ∃ e : (P.S → P.K) → Small.G.Sim × Option S.short.Named,
    H F g (.inl (.inr (.admit (1 : Fin 4) (1 : Fin 4)))) ((⟨none, fun _ => none, fun _ => False⟩, ((), f), (d, s), none), n) =
      (own >>= fun _ => own >>= fun hid => up (.inr none) >>= fun _ =>
      pure ((), (⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩, ((), f), (d, (e hid).1), (e hid).2),
        { n with keys := some (0, seeds T 0 hid) })) := by
  have nm : f.named 0 = some (0, t₀) := (Promise.kept_iff.1 k).2.2.1
  have a (e) : clerk T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) F g (.inl (.inr (.result (1 : Fin 4)))) (((), f), e) =
      .ask (.inr (.inl (.inl (0 : P.Dg)))) fun hid => .ret (some (Promise.made ⟨(1 : Fin 4), (), 0⟩ 0 hid), ((), f), e) := by
    simp only [clerk, Setup.Setting.front, Prog.serve, Setup.Setting.step, k]; rfl
  have c : (1 : Fin 4) = T.same (1 : Fin 4) ∧ T.fits () ∧ (none = some (0 : P.Dg) ∨ True ∧ ¬ False) := ⟨rfl, trivial, .inr ⟨trivial, id⟩⟩
  refine ⟨named T F g 0 (0, t₀) s, ?_⟩
  simp only [H, host, counter, Specified.gate, Setup.Setting.gate]
  rw [show ∀ (x) (f : _ → Between S P (Direct P) (fun _ => Unit) (Unit × _)), (Prog.ask x .ret >>= f) = .ask x f from fun _ _ => rfl]
  simp only [Prog.serve, a, Prog.bind, Promise.made, if_pos c]
  simp only [serve_map, Prog.serve, clerk_fix nm]
  rfl
theorem host_draw (t : Setup.Setting.Gate Small.G P) (ht : (t.runs (1 : Fin 4)).isSome) (z d s e n) : ∃ d' : Option Small.G.Dg → Small.G.Desk,
    H F g (.inl (.inr (.draw (1 : Fin 4) fun _ => ()))) ((t, z, (d, s), e), n) = (up (.inl (.inl (.draw (1 : Fin 4)))) >>= fun a : Option Small.G.Dg =>
      pure (a, (t, z, (d' a, s), e), { n with salted := n.salted ∨ a.isSome })) := by
  refine ⟨fun a => if a.isSome then { d with count := update d.count (1 : Fin 4) (d.count (1 : Fin 4) + 1) } else d, ?_⟩
  simp only [H, host, counter, Specified.gate, if_pos ht]
  rfl
theorem host_name (c n) : H F g (.inl (.inr (.hash (.inl x₀)))) (c, n) = (up (.inl (.inr (.hash (.name x₀)))) >>= fun rid : Small.G.Dg =>
    pure (rid, c, { n with noted := update n.noted rid (some SeedEngine.Witness.Small.inputProgram) })) := rfl
/-- The stream is laid out for the value that the look shows, so the number is zero unless this value is. -/
theorem host_seed (rid c) {n : Notes S P} (a : n.salted) (b : n.noted rid = some SeedEngine.Witness.Small.inputProgram) (o : n.Open (0, 0, rid, U)) :
    ∃ k : (Small.G.Sets → Small.G.Stream) → Low _, H F g (.inr (at' rid)) (c, n) = (up (.inr (some rid)) >>= k) ∧
      ∀ v σ h (s : σ), ∀ r ∈ (lawWith h (k v) s).support, Off rid r.1.1 → v U = 0 := by
  let z (v : Small.G.Stream) : Prog (Opened.Late Small.G) Late.Ans _ := n.lay (0, 0, rid, U) v >>= fun n => n.cell (0, 0, rid, U)
  refine ⟨fun v => (fun r => (r.1, c, r.2)) <$> (z (v U)).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l), ?_, fun v σ h s r hr ne => ?_⟩
  · simp only [H, host, counter, serve_map, ask, serve_call, binder, if_pos (show n.salted ∧ (n.noted rid).isSome ∧ _ from ⟨a, by rw [b]; rfl, o⟩)]
    exact congrArg (Prog.ask _) (funext fun v => Functor.map_map (f := Low) _ _ ((z (v U)).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l)))
  · rw [lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    rw [lawWith_via] at hr
    simp only [z, Notes.lay, b, if_pos o, Notes.cell, Keyed.fetch, update_self, LawfulMonad.bind_assoc, pure_bind, map_pure] at hr
    obtain ⟨κ, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    rw [lawWith_sample, PMF.mem_support_map_iff] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    let w₀ : S.long.Ans (at' rid).2.2 := (fun i : Fin 0 => i.elim0, (v U, w.2.1.2), 0)
    have := given_passes (event_ne_zero_iff.2 ⟨w₀, by exact rfl, by exact PMF.mem_support_uniformOfFintype _⟩) hw
    exact this.symm.trans (congrArg Prod.fst (if_neg ne))

/-! ## The late world -/
section Late
variable (k : Small.G.Dg → Small.G.Sets → Small.G.Stream)
/-- The functionality with the table `k`, and the random functions of the layer. -/
abbrev low := Common.under (fun l u => lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k l) u) (keeps (V := Late.Ans) (Own.law (Y := Y) (P := P)))
theorem low_up (c) (u) : lawWith (low k) (up c) u =
    (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k c) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [up, lawWith_call, low, Common.under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem step_up {β : Type} (c) (f : c.Ans → Low β) (u ψ) : mean (lawWith (low k) (up c >>= f) u) ψ =
    mean (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k c) u.2) fun r => mean (lawWith (low k) (f r.1) (u.1, r.2)) ψ := by
  rw [mean_lawWith_seq, low_up, mean_map]
theorem low_own (u) : ∀ r ∈ (lawWith (low k) own u).support, r.2.2 = u.2 := fun r hr => by
  rw [own, lawWith_call, low, Common.under, keeps, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨_, -, rfl⟩ := hy; rfl
theorem draws {φ : Small.G.Func} (hk : φ.known.isSome) (T) : ∀ r ∈ (lawWith (func X SeedEngine.Witness.Small.matching).answer
    (showing k (.inl (.inl (.draw (1 : Fin 4))))) (φ, T)).support, Option.isSome r.1 ∧ r.2.2 = T := fun r hr => by
  have e : lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inl (.inl (.draw (1 : Fin 4))))) (φ, T) =
      (func X SeedEngine.Witness.Small.matching).answer (.inl (.draw (1 : Fin 4))) (φ, T) := lawWith_call ..
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ hr :)
  change y ∈ (lawWith _ (user X (.draw (1 : Fin 4)) φ) T).support at hy
  rw [user, if_pos ⟨by decide, hk⟩, lawWith_map, lawWith_sample, PMF.map_comp] at hy
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨rfl, rfl⟩
theorem names (φ : Small.G.Func) : ∃ T : _ → Small.G.oracle.σ, lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inl (.inr (.hash (.name x₀))))) (φ, fun _ => none) =
    (unif Small.G.Dg).map fun rid => (rid, φ, T rid) := by
  refine ⟨fun rid => update (β := fun z => Option (Hash.Ans Small.G z)) (fun _ => none) (.name x₀) (some rid), (lawWith_call ..).trans ?_⟩
  change PMF.map _ (lawWith (ro (Setting.Hash.law Small.G)) ((·, φ) <$> call (Hash.name x₀)) fun _ => none) = _
  rw [lawWith_map, lawWith_call, ro_none _ rfl, PMF.map_comp]
  exact PMF.map_comp ..
theorem last_late {f : P.Func} (e : f.kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀)) (d s) (u : _ × Small.G.Func × _) (hu : u.2.2 = fun _ => none) :
    mean (lawWith (low k) (last.serve (H F g) ((⟨none, fun _ => none, fun _ => False⟩, ((), f), (d, s), none), {})) u) (fun r => ind r.1.1) ≤
      mean (unif Small.G.Dg) fun rid => ind (k rid U = 0) := by
  obtain ⟨T₀, φ, T₁⟩ := u
  obtain rfl : T₁ = fun _ => none := hu
  obtain ⟨a, ha⟩ := host_admit F g e d s {}
  simp only [last, serve_seq, put, serve_call, ha, LawfulMonad.bind_assoc, pure_bind]
  refine (mean_lawWith_seq ..).trans_le <| mean_le _ fun r₁ h₁ => ?_
  refine (mean_lawWith_seq ..).trans_le <| mean_le _ fun r₂ h₂ => ?_
  have e₂ := (low_own k _ _ h₂).trans (low_own k _ _ h₁)
  obtain ⟨hid, T₂, _⟩ := r₂
  cases e₂
  obtain ⟨d', hd⟩ := host_draw F g ⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩ (by simp) ((), f) d (a hid).1 (a hid).2
    { keys := some (0, seeds T 0 hid) }
  refine (step_up ..).trans_le ?_
  refine le_of_eq_of_le ((congrArg (mean · _) (lawWith_call ..)).trans ((mean_map ..).trans (mean_pure ..))) ?_
  simp only [hd, LawfulMonad.bind_assoc, pure_bind]
  refine (step_up ..).trans_le ?_
  refine mean_le _ fun r₃ h₃ => ?_
  obtain ⟨x, y⟩ := draws k (by rfl) _ r₃ h₃
  obtain ⟨_ | salt, φ', _⟩ := r₃
  · cases x
  cases y
  simp only [host_name, LawfulMonad.bind_assoc, pure_bind]
  refine (step_up ..).trans_le ?_
  refine le_of_eq_of_le ((congrArg (mean · _) (names k φ').choose_spec).trans (mean_map ..)) (mean_mono _ fun rid _ => ?_)
  obtain ⟨z, hz, w⟩ := host_seed F g rid (⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩, ((), f), (d' (some salt), (a hid).1), (a hid).2)
    (n := { keys := some (0, seeds T 0 hid), salted := False ∨ (some salt).isSome, noted := update (fun _ => none) rid (some SeedEngine.Witness.Small.inputProgram) })
    (.inr rfl) (by simp) ⟨⟨_, rfl, seed_zero hid⟩, known, rfl⟩
  simp only [serve_map, serve_call, comp_apply]
  refine (mean_lawWith_map ..).trans_le (le_of_eq_of_le (congrArg (fun x => mean (lawWith _ x _) _) hz) ((step_up ..).trans_le ?_))
  refine le_of_eq_of_le (mean_pure ..) (mean_le _ fun r hr => ?_)
  by_cases y : k rid U = 0
  · rw [ind_pos y]; exact ind_le_one _
  · exact (ind_neg fun x => y (w _ _ _ _ r hr x)).trans_le zero_le
end Late
theorem mean_at {L : Type} {V : L → Type} [∀ l, Fintype (V l)] [∀ l, Nonempty (V l)] [Fintype ((l : L) → V l)] (c : L) (ψ : V c → ℝ≥0∞) :
    mean (unif ((l : L) → V l)) (fun t => ψ (t c)) = mean (unif (V c)) ψ := by
  rw [SeedEngine.Keyed.Proof.mean_unif_update c]; simp only [update_self, mean_const]
theorem late_le : late X SeedEngine.Witness.Small.matching (opened T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) (A enter)) ≤ 1 / 4 := by
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  rw [← mean_ind_true, mean_bind]
  refine (mean_mono _ (g' := fun k => mean (unif Small.G.Dg) fun rid => ind (k rid U = 0)) fun k _ => ?_).trans ?_
  · rw [mean_ind_true, Env.law_true]
    refine mean_le _ fun u hu => ?_
    obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    cases (PMF.mem_support_pure_iff ..).1 h
    refine (congrArg (mean · _) (lawWith_via ..)).trans_le ((mean_lawWith_sample_seq ..).trans_le (mean_le _ fun u hu => ?_))
    obtain ⟨F, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨g, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨⟨⟩, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    cases (PMF.mem_support_pure_iff ..).1 hu
    refine (mean_lawWith_map ..).trans_le ((mean_lawWith_serve ..).trans_le ((mean_lawWith_map ..).trans_le ?_))
    exact le_of_eq_of_le (congrArg (fun x => mean (lawWith _ x _) _) (serve_A F g ..)) (last_late F g k entered _ _ _ rfl)
  · rw [mean_comm]
    refine mean_le _ fun rid _ => ?_
    rw [mean_at (V := fun _ => Small.G.Sets → Small.G.Stream) rid fun t => ind (t U = 0), mean_at (V := fun _ => Small.G.Stream) U fun v => ind (v = 0),
      mean_ind_eq, unif_apply, ZMod.card,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    exact ENNReal.inv_le_inv.2 (by norm_num [SeedEngine.q])

/-! ## The ideal world -/
theorem leaves_A {F : P.Dg → S.short.Fn} (h : ∀ rid, Off rid (F 0 (0 : Key) (.inl (.seed rid U)))) (l) : Leaves id ((A l).at F) := by
  induction l with
  | nil => exact fun _ _ rid => h rid
  | cons c l ih => exact fun _ => ih
theorem leaves_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {x : Prog Q R Prop} (h : Leaves id x) (k : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) :
    Leaves id (Prod.fst <$> x.serve k s) := by
  have seq {α : Type} (y : Prog Q' R' α) {f : α → Prog Q' R' Prop} (a : ∀ b, Leaves id (f b)) : Leaves id (y >>= f) := by
    induction y with
    | ret b => exact a b
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask c f ih => exact (_root_.map_bind (m := Prog Q' R') ..).symm ▸ seq (k c s) fun r => ih r.1 (h r.1) r.2
theorem goal_sure {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {T : Setup.Setting.Serves G S.short P} {X I F B RB opens}
    {Z : P.Simulator B RB} {C M} {J : Joint S P B RB Prop} (h : Leaves id J) : goal T X I F opens Z C M J = 1 := by
  have b : Leaves id (beneath T F opens Z J) := fun _ => leaves_served (leaves_served (leaves_served h _ _) _ _) _ _
  rw [goal, Net.apply_true fun a ha => ?_, ENNReal.toReal_one]
  simp only [Specified.ideal, Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
  obtain ⟨τ, -, g, -, u, -, r, hr, rfl⟩ := ha
  exact lawWith_leaves (leaves_served (leaves_served b _ _) _ _) u r hr
theorem most_good {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {f : (P.Dg → S.short.Fn) → ℝ} (x : P.Dg) (κ : S.short.Key)
    (U : G.Sets) (E : ∀ rid, S.short.Ans (.inl (.seed rid U)) → Prop) {ε : ℝ≥0∞} (hE : ∀ rid, mean (unif _) (fun a => ind (¬ E rid a)) ≤ ε)
    (few : Fintype.card G.Dg * ε ≤ 1 / 4) (pos : ∀ F, 0 ≤ f F) (good : ∀ F : P.Dg → S.short.Fn, (∀ rid, E rid (F x κ _)) → f F = 1) : 3 / 4 ≤ overF S P f := by
  let Bad (F : P.Dg → S.short.Fn) := ∃ rid ∈ (univ : Finset G.Dg), ¬ E rid (F x κ _)
  have one (rid : G.Dg) : mean (unif (P.Dg → S.short.Fn)) (fun F => ind (¬ E rid (F x κ _))) ≤ ε :=
    (mean_at (V := fun _ => S.short.Fn) x fun f => ind (¬ E rid (f κ _))).trans_le
      ((mean_at (V := fun _ : S.short.Key => S.short.Streams) κ fun f => ind (¬ E rid (f _))).trans_le
        ((mean_at (V := S.short.Ans) (.inl (.seed rid U)) fun a => ind (¬ E rid a)).trans_le (hE rid)))
  have bad : mean (unif (P.Dg → S.short.Fn)) (fun F => ind (Bad F)) ≤ 1 / 4 :=
    (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun rid _ => one rid).trans (by rwa [nsmul_eq_mul, card_univ]))
  have e : (mean (unif (P.Dg → S.short.Fn)) fun F => ind (Bad F)).toReal = (∑ F, (ind (Bad F)).toReal) / Fintype.card (P.Dg → S.short.Fn) := by
    rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _), ENNReal.toReal_natCast]
  have b := e ▸ (ENNReal.toReal_mono (by norm_num) bad).trans_eq (show _ = (1 / 4 : ℝ) by norm_num)
  have card : (0 : ℝ) < Fintype.card (P.Dg → S.short.Fn) := by exact_mod_cast Fintype.card_pos
  refine le_trans (b := (∑ F : P.Dg → S.short.Fn, (1 - (ind (Bad F)).toReal)) / Fintype.card (P.Dg → S.short.Fn)) ?_
    (div_le_div_of_nonneg_right (sum_le_sum fun F _ => ?_) card.le)
  · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self card.ne']
    linarith
  · by_cases h : Bad F
    · rw [ind_pos h, ENNReal.toReal_one, sub_self]; exact pos F
    · rw [ind_neg h, ENNReal.toReal_zero, sub_zero, good F fun rid => by_contra fun y => h ⟨rid, mem_univ _, y⟩]
theorem third {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {n : ℕ} [NeZero n] [i : Fintype (A × B × Fin n)] [Nonempty (A × B × Fin n)] :
    mean (unif (A × B × Fin n)) (fun a => ind (¬ a.2.2 ≠ 0)) ≤ 1 / n := by
  obtain rfl : i = instFintypeProd .. := Subsingleton.elim ..
  simp only [mean_unif_prod, not_not, mean_const]
  rw [mean_ind_eq, unif_apply, Fintype.card_fin, one_div]
theorem le_goal : 3 / 4 ≤ overF S P fun F => goal T X I F Sum.getLeft? (passes P) {Small.G.plus} SeedEngine.Witness.Small.matching ((A enter).at F) := by
  refine most_good (S := S) (P := P) 0 (0 : Key) U Off (ε := 1 / 2 ^ 66) (fun rid => ?_) (le_of_eq ?_) (fun _ => ENNReal.toReal_nonneg) fun F h => goal_sure (leaves_A h _)
  · exact (@third _ _ _ _ _ _ _ _ (S.short.fin (.inl (.seed rid U))) _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  · rw [SeedEngine.Witness.Small.card_Dg, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 66 = 2 ^ 64 * 4 by norm_num, mul_one_div,
      ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num [ENNReal.mul_eq_top]), mul_one, mul_comm]

/-- **Without the term in `δ` the claim `Opens` fails.** The chance of a true result is at least 3/4 in the ideal world and at most 1/4 behind the layer. -/
theorem needs_near : ¬ ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Setup.Setting.Serves G S.short P) (X : G.Profile)
    (M z b), Premises S X M {G.plus} z → Paged S b → ∀ (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
    (Z : P.Simulator B RB) (A : Caller S P B RB Prop) (N p m n), Tallied A N p m → A.Calls Sum.isRight n →
    overF S P (fun F => goal T X I F opens Z {G.plus} M (A.at F)) ≤ late X M (opened T X I M opens Z A) + cost G { z with δ := 0 } b N p m n := by
  intro h
  have reads : S.long.Reads X 1 1 := ⟨zero_le_one, fun _ _ _ _ => statDist_le_one .., .inl rfl⟩
  have pre : Premises S X SeedEngine.Witness.Small.matching {Small.G.plus} ⟨SeedEngine.q, 0, 1, 0, 1, 1⟩ :=
    ⟨four_premises.setting, four_premises.profile, four_premises.one, four_premises.rings, four_premises.linked, reads, Proof.timed_of_const reads _ fun _ _ _ => rfl,
      ⟨univ, by simp, fun _ _ _ _ x => absurd (mem_univ _) x⟩, fun _ => le_rfl, mem_singleton_self _⟩
  have := h _ Y S P T X _ _ 0 pre ⟨by simp, fun _ => by simp⟩ I _ _ Sum.getLeft? (passes P) (A enter) ⟨0, 0, 1, 0, 0⟩ 1 0 1 ?_ ?_
  · have a := le_goal
    have b := late_le
    have c : cost Small.G { (⟨SeedEngine.q, 0, 1, 0, 1, 1⟩ : Specified.Sizes) with δ := 0 } 0 ⟨0, 0, 1, 0, 0⟩ 1 0 1 < 1 / 4 := by
      simp only [cost, SeedEngine.Witness.Small.card_Dg]; norm_num
    linarith
  · refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩, ?_, ?_⟩ <;> repeat first | exact trivial | refine ⟨by first | exact Nat.zero_le _ | exact Nat.le_refl 1, fun _ => ?_⟩
  · repeat first | exact trivial | refine ⟨by first | exact Nat.zero_le _ | exact Nat.le_refl 1, fun _ => ?_⟩

end MoulinTables.Opened.Witness.Uneven
