import Cost.Proof.Flurry.Programs
/-! # Flurry on the machine: the three programs and their laws -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Cost.Range (rd ev_get ev_same signCode signFee route plainAns eufAns Solves solution solution_wins fallback)
open Cost.Nilas (ex_then ex_if code_pair left same_via)
open Cost.Nilas.Core (ev_put sized_pair)
open _root_.Flurry.Strong (readingAll)
open Common.Ladder (win_pure win_bind win_sample_bind pr_mono)
variable {F : Form} {Q κ α β : Type} {R : Q → Type} {w : ℕ}

theorem plays_map (h : α → β) (named strict) (lo : Lo F R) (ex : κ → Extra F R) (fin : Ending F κ α) (A : Rival F w) (e : Env F κ) :
    plays named strict lo ex (fun e o p d y m => h (fin e o p d y m)) A e = h <$> plays named strict lo ex fin A e := by
  simp only [plays, closing, _root_.map_bind, Functor.map_map]
abbrev ringed (lo : Lo F R) (k : Ring F) : Extra F R := fun x => (k.use x).via fun y => lo (.inl y)
def msisPre (a : Rho × Mat) : Prog _ (Plain F.G) (Env F (Ring F)) := sample (unif _) >>= fun p => sample (unif Rho) >>= fun rho =>
  (fun k => ⟨(rho, a.2), k.vk, k.ek, 0, p, k⟩) <$> drawRing F fun y => call (R := Plain F.G) (.inl y)
theorem ideal_plays (A : Rival F w) (a : Rho × Mat) (E : (f : Strong.Many F.G w) → (Fin f.m → Read) → α) {fin : Ending F (Ring F) α}
    (e : ∀ e (o : Output F.G (stock F.L) w) p d y m, e.a.2 = a.2 → fin e o p d y m = E o.f y.2) :
    aside GIn.law (sample (unif _) >>= fun p => play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ (toIdeal (strings F.G F.kit) A) (readingAll (real a.2) a.2 fun f _ x _ _ => E f x)) =
      aside Own.law (msisPre a >>= plays false true call (ringed call) fin A) := by
  rw [aside_owned, show owned (G := F.G) (fun _ : Bytes => Out) = toLow (F := F) call from funext fun | .inl _ | .inr _ => rfl]
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun p => congrArg (Prog.draw _) (funext fun rho => ?_)))
  change Prog.via _ (Prog.serve _ (toIdeal _ A rho a.2) _ >>= _) = (_ <$> _) >>= _
  rw [Common.via_bind, _root_.Flurry.via_serve, show (fun x s => ((_root_.Flurry.step (real a.2) rho a.2 x).run s).via (toLow call)) = stepBy (honest call a.2) (rho, a.2) from
    funext₂ fun _ _ => (step_via ..).symm, ideal_served, LawfulMonad.bind_assoc]
  refine .trans ?_ (bind_map_left ..).symm
  refine congrArg₂ Prog.bind (congrArg _ (funext fun y => Common.via_call ..)) (funext fun k => ?_)
  rw [plays, LawfulMonad.bind_assoc, show ((true : Bool) : Prop) = True from eq_self _]
  have h : (serverOf (honest call a.2) (rho, a.2) k).host = (srv call (rho, a.2) (ringed call k)).host := funext₂ fun | .inl _, _ | .inr _, _ => rfl
  refine congrArg₂ Prog.bind (congrArg (Prog.serve · _ _) (funext₂ fun x s => by rw [hostAt, hostOn, h])) (funext fun r => ?_)
  rw [closing, bind_map_left, h]
  refine congrArg _ (funext fun z => (Common.via_bind ..).trans ?_)
  rw [reading_checks, _root_.Flurry.via_map, checks_via, bind_map_left, ← bind_pure_comp]
  exact congrArg _ (funext fun c => show (pure (E r.1.f c.1.2) : Prog _ (Plain F.G) α) = _ from congrArg pure (e ⟨(rho, a.2), k.vk, k.ek, 0, p, k⟩ r.1 _ _ c.1 _ rfl).symm)
theorem win_leaves {σ : Type} {H : (x : Q) → σ → PMF (R x × σ)} {T f f' : α → Prop} : ∀ {p : Prog Q R α}, Leaves T p → (∀ a, T a → f a → f' a) →
    ∀ s, Common.Ladder.win H (p >>= fun a => pure (f a)) s ≤ Common.Ladder.win H (p >>= fun a => pure (f' a)) s
  | .ret a, l, h, s => (win_pure H _ s).trans_le (le_trans (by split_ifs with u v; exacts [le_rfl, absurd (h a l u) v, zero_le, le_rfl]) (win_pure H _ s).ge)
  | .draw d k, l, h, s => (win_sample_bind H d _ s).trans_le ((ENNReal.tsum_le_tsum fun b => mul_le_mul_right (win_leaves (l b) h s) _).trans (win_sample_bind H d _ s).ge)
  | .ask x k, l, h, s => (win_bind H (call x) _ s).trans_le ((ENNReal.tsum_le_tsum fun r : R x × σ => mul_le_mul_right (win_leaves (l r.1) h r.2) _).trans
      (win_bind H (call x) (fun r => k r >>= fun a => pure (f' a)) s).ge)
theorem msis_mono (W : World) {X : Type} (p : Rho × Mat → W.Prog X) (f f' : Rho × Mat → X → Vec 5 Fq × Vec 6 Fq) (h : ∀ a, Leaves (fun y => Solves a.2 (f a y) → Solves a.2 (f' a y)) (p a)) :
    (W.msis65 fun a => f a <$> p a) ≤ W.msis65 fun a => f' a <$> p a := by
  refine pr_mono _ fun s => (win_bind ..).trans_le ((ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _).trans (win_bind ..).ge)
  exact (congrArg (Common.Ladder.win _ · _) (bind_map_left ..)).trans_le ((win_leaves (h a.1) (fun _ u => u) _).trans
    (le_of_eq_of_le (by rfl) (congrArg (Common.Ladder.win W.env.answer · a.2) (bind_map_left ..)).ge))
def twinned : Ending F κ ((Mat × List (Vec 5 Fq)) × Vec 5 Fq) := fun e o _ _ y _ =>
  ((e.a.2, candidates o.f), epsilon fun d => ∃ i j, i ≠ j ∧ (y.2 i).2.1 = (y.2 j).2.1 ∧ d = (o.f.sig i).z - (o.f.sig j).z)
theorem twinned_leaves (A : Rival F w) (a : Rho × Mat) : Leaves (fun y => y.1.1 = a.2 ∧ ∃ b ∈ y.1.2, ∃ c ∈ y.1.2, y.2 = b - c) (msisPre a >>= plays false true call (ringed call) twinned A) := by
  refine Hop.leaves_bind (P := fun e : Env F (Ring F) => e.a.2 = a.2) (fun p rho => show Leaves _ (drawRing F _ >>= _) from Hop.leaves_bind (Hop.leaves_true _) fun _ _ => (rfl : a.2 = a.2)) fun e he => ?_
  refine Hop.leaves_bind (Hop.leaves_true _) fun r _ => Hop.leaves_bind (Hop.leaves_true _) fun z _ => Hop.leaves_bind (Hop.leaves_true _) fun c _ => ⟨he, ?_⟩
  have mem (i) : (r.1.f.sig i).z ∈ candidates r.1.f := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩))
  by_cases u : ∃ d, ∃ i j, i ≠ j ∧ (c.1.2 i).2.1 = (c.1.2 j).2.1 ∧ d = (r.1.f.sig i).z - (r.1.f.sig j).z
  · obtain ⟨i, j, -, -, v⟩ := epsilon_spec u
    exact ⟨_, mem i, _, mem j, v⟩
  · exact ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self, (congrArg epsilon (funext fun x => eq_false fun v => u ⟨x, v⟩)).trans (sub_zero _).symm⟩
theorem pre_map (h : α → β) (a : Rho × Mat) (fin : Ending F (Ring F) α) (A : Rival F w) : (msisPre a >>= plays false true call (ringed call) (fun e o p d y m => h (fin e o p d y m)) A) =
    h <$> (msisPre a >>= plays false true call (ringed call) fin A) := by
  rw [_root_.map_bind]; exact congrArg _ (funext fun e => plays_map h _ _ _ _ fin A e)
theorem msis_le (A : Rival F w) : World.rom.msis65 (Strong.toMsis (toIdeal (strings F.G F.kit) A)) ≤
    (realm F.G).msis65 fun a => msisPre a >>= plays false true call (ringed call) solved A := by
  have e (a : Rho × Mat) : Strong.toMsis (toIdeal (strings F.G F.kit) A) a =
      aside Own.law ((fun y => (y.2, -a.2.app y.2)) <$> (msisPre a >>= plays false true call (ringed call) twinned A)) :=
    (ideal_plays A a (fun f x => let d := epsilon fun d => ∃ i j, i ≠ j ∧ (x i).2.1 = (x j).2.1 ∧ d = (f.sig i).z - (f.sig j).z; (d, -a.2.app d))
      (fin := fun e o p d y m => (fun y => (y.2, -a.2.app y.2)) (twinned e o p d y m)) fun _ _ _ _ _ _ _ => rfl).trans (congrArg (aside _) (pre_map (fun y => (y.2, -a.2.app y.2)) a twinned A))
  have e' := (Common.Ladder.sideOracles _ _ (Own.law (G := F.G))).2.2.1 1048182 1047554
    fun a => (fun y => (y.2, -a.2.app y.2)) <$> (msisPre a >>= plays false true call (ringed call) twinned A)
  refine ((congrArg World.rom.msis65 (funext e)).trans e'.symm).trans_le ((msis_mono (realm F.G) _ _ (fun _ y => solution y.1.1 y.1.2) fun a =>
    _root_.Nilas.Plan.lmono (twinned_leaves A a) fun y ⟨u, b, hb, c, hc, v⟩ s => u ▸ solution_wins hb hc (v ▸ u ▸ s)).trans_eq ?_)
  have s : @solved F (Ring F) = fun _ e o p d y m => (fun y : (Mat × List (Vec 5 Fq)) × Vec 5 Fq => solution y.1.1 y.1.2) (twinned e o p d y m) := by
    funext _ e o p d y m; simp only [solved, twinned]
  have e'' (a : Rho × Mat) : (msisPre a >>= plays false true call (ringed call) solved A) =
      (fun y => solution y.1.1 y.1.2) <$> (msisPre a >>= plays false true call (ringed call) twinned A) := by
    rw [s]; exact pre_map (fun y : (Mat × List (Vec 5 Fq)) × Vec 5 Fq => solution y.1.1 y.1.2) a twinned A
  exact (congrArg (realm F.G).msis65 (funext e'')).symm
/-! ## The forger and the distinguisher -/
abbrev Asked (β : Type) := Two (fun _ : Bytes => Out) fun _ : Bytes => Option β
def sent (β : Type) (x : (Bytes ⊕ Bytes) ⊕ GIn F.G) : Prog _ (Beyond F.G β) (Two (Asked β) GIn.Ans x) := (owned (Asked β) x).via (shuffle β)
/-- A reduction that draws the keys of all parties, draws a value, and runs the set-up. -/
theorem keyed_run {X : Type} [Fintype X] [Nonempty X] {strict : Bool} (A : Rival F w) (e : (Party F.G → (stock F.L).PK × (stock F.L).SK) → (Party F.G → Bytes × Bytes) → X → Extra F (Asked β)) (env : Ring F → X → Rho × Mat → Env F κ) (ex : κ → Extra F (Beyond F.G β))
    (out : Strong.Many F.G w × Prop × Board F → Prop → Mem F.G → α) (fin : Ending F κ α)
    (vk : Ring F → X → Party F.G → Instance) (ek : Ring F → X → Party F.G → Bytes) (own : Ring F → X → Party F.G → PairKey) {st : Prop} (hs : st = strict)
    (h₁ : ∀ k u a, env k u a = ⟨a, vk k u, ek k u, own k u, 0, (env k u a).rest⟩) (h₂ : ∀ (k : Ring F) u a x, (e k.1 k.2 u x).via (fun z => sent β (.inl z)) = ex (env k u a).rest x)
    (h₃ : ∀ e (o : Output F.G (stock F.L) w) p d y m, out (o.f, p, d) (verdict e.a o.f y.1) m = fin e o p d y m) : ∃ B,
    ((each F.G.N fun _ => (stock F.L).keygen).via (fun y => call (R := Asked β) (.inl y)) >>= fun id => (each F.G.N fun _ => F.kit.kem.keygen).via (fun y => call (R := Asked β) (.inl y)) >>= fun kem =>
      sample (unif X) >>= fun u => Setup.run (fun y => call (Sum.inl y)) (e id kem u) (front (strings F.G F.kit) st (ek (id, kem) u) (own (id, kem) u) (vk (id, kem) u) A) out) = aside Own.law B ∧
    B.via (shuffle β) = (drawRing F (fun y => raised β (.inl y)) >>= fun k => sample (unif X) >>= fun u => env k u <$> sample (unif (Rho × Mat))) >>= plays true strict (raised β) ex fin A := by
  subst hs
  choose B b b' using fun (k : Ring F) u => run_via (fun y => call (R := Asked β) (Sum.inl y)) (e k.1 k.2 u) (front (strings F.G F.kit) strict (ek k u) (own k u) (vk k u) A) out
  refine ⟨(((each F.G.N fun _ => (stock F.L).keygen).via (fun y => call (R := Asked β) (.inl y))).via (left GIn.Ans) >>= fun id =>
    ((each F.G.N fun _ => F.kit.kem.keygen).via (fun y => call (R := Asked β) (.inl y))).via (left GIn.Ans) >>= fun kem => sample (unif X) >>= fun u => B (id, kem) u).via (owned _), ?_, ?_⟩
  · rw [← aside_owned, aside_first]
    refine congrArg _ (funext fun id => .trans (congrArg _ (funext fun kem => ?_)) (aside_first ..).symm)
    exact congrArg (Prog.draw _) (funext fun u => b (id, kem) u)
  · have up {γ : Type} (p : P γ) : ((p.via fun y => call (R := Asked β) (.inl y)).via (left GIn.Ans)).via (sent (F := F) β) = p.via fun y => raised β (.inl y) := by
      rw [Common.via_via, Common.via_via]; rfl
    rw [Common.via_via]
    change Prog.via (sent β) _ = _
    simp only [drawRing, Common.via_bind, up, Common.via_each, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bind_map_left]
    refine congrArg _ (funext fun id => congrArg _ (funext fun kem => congrArg (Prog.draw _) (funext fun u => ?_)))
    refine (b' (id, kem) u _ _ (sent β) (raised β) (fun _ => rfl) fun _ => rfl).trans (congrArg (Prog.draw _) (funext fun a => ?_))
    change Prog.serve _ (front _ _ _ _ _ A a) _ >>= _ = plays true strict (raised β) ex fin A (env (id, kem) u a)
    refine (congrArg (· >>= _) (front_served ..)).trans ?_
    rw [funext (h₂ (id, kem) u a), LawfulMonad.bind_assoc, h₁ (id, kem) u a, plays]
    refine congrArg _ (funext fun r => ?_)
    rw [bind_map_left, closing]
    exact congrArg _ (funext fun z => congrArg (· <$> _) (funext fun c => h₃ ⟨a, _, _, _, _, _⟩ ..))
theorem onH_sent {γ : Type} (p : P γ) : (p.via fun y => call (R := Asked β) (.inl y)).via (fun z => sent (F := F) β (.inl z)) = p.via fun y => raised β (.inl y) := Common.via_via ..
def eufUse (p : Party F.G) (k : Ring F) : Extra F (Beyond F.G Sig)
  | .sign i m => if i = p then call (R := Beyond F.G Sig) (.inr m) else ringed (raised Sig) k (.sign i m) | x => ringed (raised Sig) k x
def eufPre (p : Party F.G) (pk : Instance) : Prog _ (Beyond F.G Sig) (Env F (Ring F)) := drawRing F (fun y => raised Sig (.inl y)) >>= fun k => sample (unif _) >>= fun own =>
  (fun a => ⟨a, update k.vk p pk, k.ek, own, 0, k⟩) <$> sample (unif (Rho × Mat))
theorem euf_plays (A : Rival F w) (p : Party F.G) : (stock F.L).euf World.rom.env (toEuf (strings F.G F.kit) A p) =
    (realm F.G).euf65 false F.L fun pk => eufPre p pk >>= plays true false (raised Sig) (eufUse p) (forged p) A := by
  have H (pk : Instance) : ∃ B, toEuf (strings F.G F.kit) A p pk = aside Own.law B ∧ B.via (shuffle Sig) = eufPre p pk >>= plays true false (raised Sig) (eufUse p) (forged p) A :=
    keyed_run (strict := false) A _ (fun k own a => ⟨a, update k.vk p pk, k.ek, own, 0, k⟩) (eufUse p) _ (forged p)
      (fun k _ => update k.vk p pk) (fun k _ => k.ek) (fun _ own => own) (st := False) (by simp) (fun _ _ _ => rfl) (fun k u a x => by
        cases x with
        | sign i m =>
          by_cases h : i = p
          exacts [(congrArg (Prog.via _) (if_pos h)).trans (if_pos h).symm, (congrArg (Prog.via _) (if_neg h)).trans ((onH_sent _).trans (if_neg h).symm)]
        | _ => exact onH_sent _) fun _ _ _ _ _ _ => rfl
  choose B e e' using H
  exact (congrArg ((stock F.L).euf World.rom.env) (funext e)).trans ((euf_aside F.L B).trans (congrArg ((realm F.G).euf65 false F.L) (funext e')))
abbrev Held' (F : Form) := Ring F × Challenge × (Party F.G → Party F.G → PairKey)
def kemUse (y : Party F.G × Party F.G) (k : Held' F) : Extra F (Beyond F.G PairKey)
  | .encaps h i j e => if (i, j) = y then pure k.2.1.2 else (fun c => (c.1, if (i, j) ∈ pairs F.G ∧ toLex (i, j) < toLex y then k.2.2 i j else c.2)) <$> ringed (raised PairKey) k.1 (.encaps h i j e)
  | .decaps h i j c => if j = y.2 then (·.getD 0) <$> call (R := Beyond F.G PairKey) (.inr c) else ringed (raised PairKey) k.1 (.decaps h i j c) | x => ringed (raised PairKey) k.1 x
def kemPre (y : Party F.G × Party F.G) (ch : Challenge) : Prog _ (Beyond F.G PairKey) (Env F (Held' F)) := drawRing F (fun y => raised PairKey (.inl y)) >>= fun k => sample (unif _) >>= fun u =>
  (fun a => ⟨a, k.vk, update k.ek y.2 ch.1, fun j => u j j, 0, k, ch, u⟩) <$> sample (unif (Rho × Mat))
theorem kem_plays (A : Rival F w) (y : Party F.G × Party F.G) : F.kit.kem.cca World.rom.env (toKem (strings F.G F.kit) A y) =
    (F.kit.among F.G).cca (realm F.G).env fun ch => kemPre y ch >>= plays true true (raised PairKey) (kemUse y) beyond A := by
  have H (ch : Challenge) : ∃ B, toKem (strings F.G F.kit) A y ch = aside Own.law B ∧ B.via (shuffle PairKey) = kemPre y ch >>= plays true true (raised PairKey) (kemUse y) beyond A := by
    obtain ⟨e, he, h⟩ : ∃ e : (Party F.G → (stock F.L).PK × (stock F.L).SK) → (Party F.G → Bytes × Bytes) → (Party F.G → Party F.G → PairKey) → Extra F (Asked PairKey),
        toKem (strings F.G F.kit) A y ch = ((each F.G.N fun _ => (stock F.L).keygen).via (fun y => call (R := Asked PairKey) (.inl y)) >>= fun id =>
          (each F.G.N fun _ => F.kit.kem.keygen).via (fun y => call (R := Asked PairKey) (.inl y)) >>= fun kem => sample (unif _) >>= fun u => Setup.run (fun y => call (Sum.inl y)) (e id kem u)
            (front (strings F.G F.kit) True (update (fun i => (kem i).1) y.2 ch.1) (fun j => u j j) (fun i => (id i).1) A) fun y => Strong.Beyond y.1) ∧
        ∀ (k : Ring F) u x, (e k.1 k.2 u x).via (fun z => sent PairKey (.inl z)) = kemUse y (k, ch, u) x := ⟨_, rfl, fun k u x => by
      cases x with
      | sign i m => exact onH_sent _
      | encaps _ i j e =>
        by_cases h : (i, j) = y
        exacts [(congrArg (Prog.via _) (if_pos h)).trans (if_pos h).symm,
          (congrArg (Prog.via _) (if_neg h)).trans (((Common.via_map ..).trans (congrArg _ (onH_sent _))).trans (if_neg h).symm)]
      | decaps _ _ j c =>
        by_cases h : j = y.2
        exacts [(congrArg (Prog.via _) (if_pos h)).trans (if_pos h).symm, (congrArg (Prog.via _) (if_neg h)).trans ((onH_sent _).trans (if_neg h).symm)]⟩
    have := keyed_run (strict := true) A e (fun k u a => ⟨a, k.vk, update k.ek y.2 ch.1, fun j => u j j, 0, k, ch, u⟩) (kemUse y) (fun y => Strong.Beyond y.1) beyond
      (fun k _ => k.vk) (fun k _ => update k.ek y.2 ch.1) (fun _ u j => u j j) (st := True) (by simp) (fun _ _ _ => rfl) (fun k u _ => h k u) fun _ _ _ _ _ _ => rfl
    rw [he]; exact this
  choose B e e' using H
  exact (congrArg (F.kit.kem.cca World.rom.env) (funext e)).trans ((cca_aside F.kit B).trans (congrArg ((F.kit.among F.G).cca (realm F.G).env) (funext e')))
variable [hF : Fine F] (hS : StepCode F (fun _ => True) (2 ^ 18)) (hC : CertifiedCode F) (hK : ChecksCode F) (kit : KitCode F)
theorem use_size (rc ask : Code) (h : rc.size ≤ 10) (h' : ask.size ≤ 10) : (useCode F (signCode F.L hF.out.2.2.2.2).code rc (lookBy ask)).size ≤ F.kit.enc.size + F.kit.dec.size + 53000 := by
  have := size_useCode (F := F) (signCode F.L hF.out.2.2.2.2).code rc (lookBy ask)
  have : (signCode F.L hF.out.2.2.2.2).code.size ≤ 52000 := Sized.out
  have : (lookBy ask).size ≤ ask.size + 4 := by simp only [Code.size, Nat.size_zero]; omega
  omega
include hS hC hK kit
theorem msisProgram (hR : RealCode F false) (hD : FrontCode F true) : MsisProgram F := by
  let draw := (ring_made kit .ask).code
  have : Sized draw (F.kit.gen.size + 9411) := ⟨Sized.out⟩
  let pre : Code := .comp (.comp (.comp (seat (.pair (.pair (.comp .snd .fst) (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp loadMat.code (.comp .snd (.comp .fst (.comp .fst .fst)))))
    (vkCode F .snd) (ekCode F .snd) (zeros_made (F := F)).code (.comp (squared_made F).code (.comp .snd (.comp .fst .fst))) .snd) (.pair .id draw)) (.pair .id (bytes_fixed 32).code)) (.pair .id (square_made F).code)
  obtain ⟨M, z, e, h⟩ := playing (κ := Ring F) (R := Plain F.G) (I' := Rho × Mat) (α' := Vec 5 Fq × Vec 6 Fq) false true hS hR hD hC hK (ask := .ask) (ans := plainAns) (a := pre) (b := solved_made.code) (by decide)
    (Sized.out.trans (by decide)) (Sized.out.trans (by simp only [wd_eq, sizes, Nat.size_zero, Nat.size_one, show Nat.size 32 = 6 by decide]; omega))
    ((use_size (F := F) ringCode .ask (by decide) (by decide)).trans (by omega)) (Sized.out.trans (by decide))
  refine ⟨M, z, fun g t w x A ht hA => ?_⟩
  intro E
  have C := h g (long g) t w x A 0 0 call ring (ringed call) solved msisPre (fun s => Quickly F (Plain F.G) g E M s ∧ Passes g E M (known (num 0)) (List.range 7) id s) hA asking_plain
    (fun s q => ⟨q, passes_plain e _ s⟩) (query_ex asking_plain)
    (fun a _ => (ex_then ((square_made F).spec _ _ _ (code a)) fun p => ex_then ((bytes_fixed 32).spec lib 0 _ _ _ _) fun rho => Ex.mapBy
      ((ring_made kit .ask).spec _ _ _ call g t _ asking_plain ht) fun k =>
        ev_seat (v := pair (pair (pair (code a) p.w) rho.w) k.w) (e := ⟨(rho.a, a.2), k.a.vk, k.a.ek, 0, p.a, k.a⟩) (((rd (r := asCode) (x := (rho.a, a.2)) (.pair (.comp .snd .fst) (.comp .snd (.comp .fst (.comp .fst .fst)))) 11 rfl
          (by rw [rho.ok.1]; rfl)).two (evAfter (k := 7) (loadMat.spec lib a.2) rfl)).as fun _ ⟨_, _, e, u, u'⟩ => by subst e; exact ⟨u, u'⟩) (ev_vk (ev_snd k.ok)) (ev_ek (ev_snd k.ok))
          (zeros_made.spec _) (evAfter (k := 5) ((squared_made F).spec _ _ p.ok) rfl) (ev_snd k.ok)).mono (fun _ _ => id) (by rw [show wd 32 = 7 by decide +kernel]; omega))
    (fun k z hk => by
      have u := uses_ring kit asking_plain ht (rc := ringCode) (W := x.W) (z := z) rfl (by decide) hk
      exact ⟨fun i m l => (u.1 i m l).mono (fun _ _ => id) (by omega), fun b i j e l => (u.2.1 b i j e l).mono (fun _ _ => id) (by omega),
        fun b i j c l => (u.2.2 b i j c l).mono (fun _ _ => id) (by omega)⟩)
    fun n B l => solved_made.spec _ ring x.W w n B l
  refine ⟨⟨(show steps F w g t x + (x.qS * (0 + F.N * 0) + x.l * (F.N ^ 2 * (0 + 0))) = steps F w g t x by simp) ▸ C.1, ?_⟩, (msis_le A).trans (msis_same fun a => same_of_close' (C.2 a (size_seed a))).le⟩
  exact pointwise_marked (m := anyCall) (e ▸ Plain.mono (show Cost.Plain anyCall plainAns _ by unfold plainAns route; infer_instance) (by decide)) (e ▸ show plainAns.simple by decide)
    fun _ _ => rfl
omit hS hC hK kit hF in
theorem marked {β : Type} [Data β] : ∀ y : (Bytes ⊕ Own F.G) ⊕ Bytes, leftCall (code y) → y.isLeft
  | .inl _, _ => rfl | .inr _, h => absurd (of_decide_eq_true h) nofun
omit hS hC hK kit hF in
theorem plain_euf : Cost.Plain leftCall eufAns 1 := Plain.mono (show Cost.Plain leftCall eufAns _ by unfold eufAns route; infer_instance) (by decide)
omit hS hC hK kit in
/-- The tag of a step and its first party, against constants. -/
theorem ev_tagged {k j : ℕ} (hk : k < 4) (hj : j < 4) (i p : Party F.G) (x z : Val) : Ev lib (pair (pair (num k) (pair (code i) x)) z) (k = j ∧ i = p) (sized 2)
    (ap .eq (.pair (.comp .fst .fst) (.comp (nth 1) .fst)) (.pair (.num j) (.num p.val))) 60 := by
  have a := Honest.party_size i; have b := Honest.party_size p
  have c : (code k).size ≤ 3 := Nilas.size_nat (k := 2) hk; have d : (code j).size ≤ 3 := Nilas.size_nat (k := 2) hj
  exact (ev_same (rd (r := sized 12) (x := (k, i)) _ 9 ⟨rfl, by change (code k).size + (code i).size + 1 ≤ _; omega⟩)
    (rd (r := sized 12) (x := (j, p)) (.pair (.num j) (.num p.val)) _ ⟨rfl, by change (code j).size + (code p).size + 1 ≤ _; omega⟩)
    ⟨fun e => Prod.mk.inj (code_inj e), fun e => by rw [e.1, e.2]⟩).le (by change j.size + 1 ≤ 3 at d; change p.val.size + 1 ≤ 8 at b; omega)
omit hS hC hK kit hF in
theorem ex_test {J : Port Q R} {v c c' c'' m n n'} {P : Prop} {p : Prog Q R α} {r : Rep α} (h : Ev lib v P (sized 2) c m) (h' : P → Ex lib 0 J v p r c' n) (h'' : ¬ P → Ex lib 0 J v p r c'' n') :
    Ex lib 0 J v p r (.ite c c' c'') (m + max n n' + 1) := by
  have : Ex lib 0 J v (if P then p else p) r _ _ := ex_if h h' h''
  rwa [ite_self] at this
theorem eufProgram (hR : RealCode F true) (hD : FrontCode F false) : EufProgram F := fun p => by
  let draw := (ring_made kit tagged).code
  have : Sized draw (F.kit.gen.size + 9415) := ⟨Sized.out⟩
  have sp := Honest.party_size p
  have : Sized (.num p.val) 8 := ⟨sp⟩
  let k : Code := .comp .snd (.comp .fst .fst)
  let pre : Code := .comp (.comp (.comp (seat .snd (ap .put (vkCode F k) (.pair (.num p.val) (.comp .fst (.comp .fst .fst)))) (ekCode F k) (.comp .snd .fst) (blank_made F).code k)
    (.pair .id seedA_made.code)) (.pair .id (keys_made F).code)) (.pair .id draw)
  let use := useCode F (signCode F.L hF.out.2.2.2.2).code ringCode (lookBy tagged)
  have su : use.size ≤ _ := use_size ringCode tagged (by decide) (by decide)
  obtain ⟨M, z, e, h⟩ := playing (κ := Ring F) (R := Beyond F.G Sig) (I' := Instance) (α' := Bytes × Sig) true false hS hR hD hC hK (ask := tagged) (ans := eufAns) (a := pre) (b := (forged_made p).code)
    (use := .ite (ap .eq (.pair (.comp .fst .fst) (.comp (nth 1) .fst)) (.pair (.num 0) (.num p.val))) (.comp .ask (.pair (.num 1) (.comp .snd (.comp .snd .fst)))) use) (by decide)
    (Sized.out.trans (by decide)) (Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one]; omega))
    (by change p.val.size + 1 ≤ 8 at sp; simp only [Code.size, nth, Nat.size_zero, Nat.size_one]; omega) (Sized.out.trans (by decide))
  refine ⟨M, z, fun g t w x A ht hA => ?_⟩
  have C (ζ : ℕ → ℕ) (hζ : Monotone ζ) := h g (beside g ζ) t w x A (ζ (2 * x.W + 2 ^ 20)) 0 (raised Sig) ring (eufUse p) (forged p) (eufPre p)
    (fun s => Quickly F (Beyond F.G Sig) g (library g (beside g ζ)) M s ∧ Passes g (library g (beside g ζ)) M (known (num 0)) (List.range 7) (node (known (num 0))) s) hA asking_beyond
    (fun s q => ⟨q, passes_beyond e _ s⟩) query_beyond
    (fun pk _ => (ex_then ((ring_made kit tagged).spec _ _ _ _ g t _ asking_beyond ht) fun r =>
      ex_then ((keys_made F).spec _ _ _ _) fun o => Ex.mapBy (seedA_made.spec _ _ _ _) fun a => by
        have K : Ev lib (pair (pair (pair (code pk) r.w) o.w) a.w) r.a ring k 5 := rd k 5 r.ok
        exact ev_seat (e := ⟨a.a, update r.a.vk p pk, r.a.ek, o.a, 0, r.a⟩) (ev_snd a.ok) (ev_put (ev_vk K) (⟨_, _, rfl, ⟨rfl, sp⟩, sp⟩ : Ev lib _ p (sized 8) (.num p.val) 8)
          (rd (.comp .fst (.comp .fst .fst)) 5 rfl)) (ev_ek K) (Short.ev_sf o.ok) ((blank_made F).spec _) K).mono (fun _ _ => id) (by omega))
    (fun r z hk => by
      have u := uses_ring kit (asking_beyond (β := Sig) (ζ := ζ)) ht (rc := ringCode) (W := x.W) (z := z) rfl (by decide) hk
      have rq : 2 ^ 16 ≤ request g := Nat.le_add_left ..
      refine ⟨fun i m l => (ex_test (ev_tagged (k := 0) (by decide) (by decide) i p _ z) (fun e => ?_) fun e => ?_).mono (fun _ _ => id)
          (show 60 + max (signFee (price g) F.L (big x.W + 2 ^ 12) + ζ (2 * x.W + 2 ^ 20)) (signFee (price g) F.L (big x.W + 2 ^ 12) + 80) + 1 ≤ _ by omega),
        fun b i j c l => (ex_test (n := 0) (ev_tagged (k := 1) (by decide) (by decide) i p _ z) (fun e => absurd e.1 (by decide)) fun _ => u.2.1 b i j c l).mono (fun _ _ => id) (by omega),
        fun b i j c l => (ex_test (n := 0) (ev_tagged (k := 2) (by decide) (by decide) j p _ z) (fun e => absurd e.1 (by decide)) fun _ => u.2.2 b i j c l).mono (fun _ _ => id) (by omega)⟩
      · rw [show eufUse p r (.sign i m) = call (R := Beyond F.G Sig) (.inr m) from if_pos e.2]
        have a := toll_mono g (show big x.W + 2 ^ 12 + 3 ≤ big x.W + 2 ^ 12 + 2 ^ 15 by omega)
        have b : toll g (big x.W + 2 ^ 12 + 2 ^ 15) ≤ toll (price g) (big x.W + 2 ^ 12 + 2 ^ 15) := Nat.mul_le_mul_right _ (by unfold price; omega)
        exact (request_ex hζ (rd (r := sized (big x.W + 2 ^ 12)) (x := m) _ 5 ⟨rfl, l⟩) (B := 2 * x.W + 2 ^ 20) (by simp only [big]; omega)).mono (fun _ _ => id) (by unfold signFee; omega)
      · rw [show eufUse p r (.sign i m) = ringed (raised Sig) r (.sign i m) from if_neg fun x => e ⟨rfl, x⟩]; exact u.1 i m l)
    fun n B l => (forged_made p).spec _ ring x.W w n B l
  refine ⟨fun ζ hζ => ⟨?_, pointwise_marked (e ▸ plain_euf) (e ▸ show eufAns.simple by decide) (marked (β := Sig))⟩, (euf_plays A p).trans_le ?_⟩
  · have := (C ζ hζ).1
    rwa [show x.qS * (ζ (2 * x.W + 2 ^ 20) + F.N * 0) + x.l * (F.N ^ 2 * (ζ (2 * x.W + 2 ^ 20) + 0)) = (x.qS + x.l * F.N ^ 2) * ζ (2 * x.W + 2 ^ 20) by ring] at this
  exact Nilas.euf_close ((realm F.G).mldsa false Stock.key F.L 55) _ (d := inferInstanceAs (Data ((Bytes ⊕ Own F.G) ⊕ Bytes))) (d' := (inferInstance : ∀ y, Data (Beyond F.G Sig y))) (ρ := 2 ^ 17)
    (fun | .inl _, r => (out_size r).le.trans (by decide) | .inr z, r => answer_size z r)
    (fun sk m => _root_.Nilas.Plan.lmono (Gyre.sign_short _ F.L sk.1 sk.2 m) fun _ u => le_trans u (by decide))
    fun pk => (C 0 fun _ _ _ => le_rfl).2 pk (size_instance pk)
end Cost.Flurry.Honest
