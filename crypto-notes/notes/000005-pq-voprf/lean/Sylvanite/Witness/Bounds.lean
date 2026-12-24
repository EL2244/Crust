import Sylvanite.Spec.Cost.Data
import Sylvanite.Proof.Math.Oracle.Extends
/-!
The driver never reaches its bounds. The definitions below repeat those of Spec/Cost with `n` in place of `Env.fuel` and `d` in
place of 2^128 (`at_bounds`). A machine that returns on every path, as `Machines.Run` says, is the same program at all
larger bounds (`unreached`).
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Witness.Bounds
open Cost Final Impl Scheme Seeding
open Sylvanite.Comp hiding pure

section
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} (n : ℕ) (E : Env Q R) (P : Program) (C : Codec G RG)

def feed : List Msg → P.σ → Comp Q R (Option (List (List Bytes)))
  | [], _ => pure (some [])
  | m :: ms, s => Env.andThen (E.go P n s false m []) fun o => Option.map (o.2 :: ·) <$> feed ms o.1

def answer (q : Bytes ⊕ G) : Option P.σ → Comp Q R (SumR (fun _ => Block) RG q × Option P.σ)
  | some s => (fun o => (C.dec q (o.elim [] Prod.snd), o.map Prod.fst)) <$> E.go P n s false (C.enc q) []
  | none => pure (C.dec q [], none)

def serve : ∀ q : (timed.E ⊕ Bytes) ⊕ G, Option P.σ →
    Comp Q R (SumR (SumR timed.RE fun _ => Block) RG q × Option P.σ)
  | .inl (.inl k), s => (·, s) <$> E.tick k
  | .inl (.inr b), s => if C.direct then (·, s) <$> E.hash b else answer n E P C (.inl b) s
  | .inr q, s => answer n E P C (.inr q) s

def drive (start : Msg × List Word) (A : List Bytes → timed.Adv G RG (Option α)) (out : α → List Msg) :
    Comp Q R (Option (List (List Bytes))) :=
  Env.andThen (E.go P n P.init false start.1 start.2) fun o => do
    let (a, s) ← (A o.2).sim (serve n E P C) (some o.1)
    match a, s with
    | some a, some s => feed n E P (out a) s
    | _, _ => pure none
end

def tableAt {X : Type} {RX : X → Type} (n : ℕ) (P : Program) (dec : List Bytes → Option X)
    (enc : ∀ x, RX x → List Bytes) : Env (TOp ⊕ X) (SumR TOp.Ans RX) :=
  { tableEnv P dec enc with
    run := fun routed f => Upper.lift (fun b =>
      match routed, toSlice b with
      | true, some s => do
        Upper.op (.tick (P.routeTr s).length)
        if Option.ofResult (P.route s) = some true then Upper.op (.hash b) else Upper.op (.priv b)
      | _, _ => Upper.op (.hash b)) (f.tree n []) }

noncomputable def machine {S : Suite} {X : Type} {RX : X → Type} (n : ℕ) (o : S.H.Out → Bytes) (dec : List Bytes → Option X)
    (enc : ∀ x, RX x → List Bytes) (cf : omu.Conf) (cx : params_ctx.Ctx) (x : List Word) (A : Forger S) :
    Machine X RX (Option Bool) :=
  Upper.compile (Option.map (fun r => !(r.getLastD []).isEmpty) <$>
    drive n (tableAt n (omuProgram cf cx) dec enc) (omuProgram cf cx) (omuCodec o) ((0#u8, []), x)
      (fun m => A (m.headD [])) (omuOut o))

section
variable {G G' κ κ' α β : Type} {RG : G → Type} {RG' : G' → Type} (n d : ℕ) (L : Layer G RG G' RG' κ κ' α β)

noncomputable def layerAt : Env ((timed.E ⊕ Bytes) ⊕ G') (SumR (SumR timed.RE fun _ => Block) RG') :=
  { L.env with
    run := fun r f => if r then embed (Upper.lift (routed L.P) (f.tree n [])).compile else Model.alone (f.tree n []) }

noncomputable def finish : List Msg → ℕ → L.P.σ → timed.Adv G' RG' (Option (List (List Bytes)))
  | m :: ms, d, s => Env.andThen ((layerAt n L).go L.P n s false m []) fun o =>
      Option.map (o.2 :: ·) <$> finish ms d o.1
  | [], d + 1, s => Env.andThen ((layerAt n L).go L.P n s false (255#u8, []) []) fun o =>
      if o.2 = [] then pure (some []) else Option.map (o.2 :: ·) <$> finish [] d o.1
  | [], 0, _ => pure none

noncomputable def run (A : κ → timed.Adv G RG (Option α)) (k : κ') : timed.Adv G' RG' (Option β) :=
  Env.andThen ((layerAt n L).go L.P n L.P.init false (0#u8, L.start k) []) fun o => do
    let (some a, some s) ← (A (L.give o.2)).sim (serve n (layerAt n L) L.P L.C) (some o.1) | pure none
    Option.map L.result <$> finish n L (L.out a) d s
end

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (n d : ℕ) (id : U8) (cx : params_ctx.Ctx)

noncomputable def oneKey (i : ℕ) (A : timed.Adv Srv (Srv.Ans ℕ) (Option Forgery)) : Forger (C.suite N) :=
  run n d (cacheLayer cx) (run n d (guessLayer id (u128 i)) fun _ => A)

noncomputable def viaForger {α} (u i : ℕ) (A : timed.Adv Srv (Srv.Ans ℕ) (Option α)) : Forger (C.suite N) :=
  oneKey n d id cx i (run n d (forgerLayer cx (u128 u) α) (fun _ => A) ())

noncomputable def forgers (conf : ℕ → ℕ → omu.Conf) : Machines (C.suite N) ℕ :=
  { machines id cx conf with
    omu := fun i A => oneKey n d id cx i (some <$> A)
    prf := fun u i A => viaForger n d id cx u i (some <$> A)
    pw := fun u i A => viaForger n d id cx u i (run n d (victimLayer cx _) (fun _ => some <$> A) ()) }
end

/-! ### At the bounds of Spec/Cost -/

section
variable {Q G G' κ κ' α β : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type}

theorem feed_eq (E : Env Q R) (P ms s) : feed Env.fuel E P ms s = E.feed P ms s := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp only [feed, Env.feed, ih]

theorem serve_eq (E : Env Q R) (P) (C : Codec G RG) : serve Env.fuel E P C = E.serve P C := by
  funext q s; rcases q with (_ | _) | _ <;> cases s <;> rfl

theorem drive_eq (E : Env Q R) (P) (C : Codec G RG) (x A) (out : α → _) : drive Env.fuel E P C x A out = E.drive P C x A out := by
  simp only [drive, Env.drive, feed_eq, serve_eq]
  rfl

theorem tableAt_eq {X} {RX : X → Type} (P dec) (enc : ∀ x, RX x → _) : tableAt Env.fuel P dec enc = tableEnv P dec enc := rfl

theorem run_eq (L : Layer G RG G' RG' κ κ' α β) : run Env.fuel (2 ^ 128) L = L.run := by
  have e : layerAt Env.fuel L = L.env := rfl
  have f : ∀ ms d s, finish Env.fuel L ms d s = L.finish ms d s := fun ms d s => by
    fun_induction Layer.finish L ms d s <;> rw [finish] <;> simp only [e, *]
  funext A k
  simp only [run, Layer.run, e, f, serve_eq]
  rfl
end

theorem at_bounds :
    (∀ S X RX, @machine S X RX Env.fuel = fun o => omuMachine o) ∧
      ∀ P C N id cx conf, @forgers P C N Env.fuel (2 ^ 128) id cx conf = machines id cx conf := by
  refine ⟨fun S X RX => ?_, fun P C N id cx conf => ?_⟩
  · funext o dec enc cf cx x A
    rw [machine, omuMachine, tableAt_eq, drive_eq]
  · simp only [forgers, machines, viaForger, oneKey, Cost.viaForger, Cost.oneKey, run_eq]

/-! ### Larger bounds -/

section
variable {Q G G' κ κ' α β : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type}

theorem andThen {c c' : Comp Q R (Option α)} {k k' : α → Comp Q R (Option β)} (h : Ext c c')
    (hk : ∀ a, Ext (k a) (k' a)) : Ext (Env.andThen c k) (Env.andThen c' k') :=
  h.bind (by rintro _ rfl _ e; exact Eq.symm e) (by rintro (_ | a); exacts [.pure _, hk a])

theorem compile {X RX} {U U' : Upper X RX (Option α)} (h : Ext U U') : Ext U.compile U'.compile :=
  (h.sim (dead := fun _ => False) nofun (fun _ _ => .refl _) _).map _ (by
    rintro ⟨_, _ | _⟩ (rfl | ⟨⟨⟩⟩) <;> rfl)

theorem tree (f : Code α) {n m} (h : n ≤ m) (L) : Ext (f.tree n L) (f.tree m L) := by
  induction n generalizing m L with
  | zero =>
    unfold Code.tree; dsimp only; split; exact .refl _
    cases (f _).asked[L.length]? with
    | none => exact .refl _
    | some b => exact Ext.stop _
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold Code.tree; dsimp only; split; exact .refl _
    cases (f _).asked[L.length]? with
    | none => exact .refl _
    | some b => exact .query _ fun _ => ih (by omega) _

variable {E : Env Q R} {P : Program} {r : {α : Type} → Bool → Code α → Comp Q R (Option α)}
  (hr : ∀ {α} b (f : Code α), Ext (E.run b f) (r b f)) {n m : ℕ} (h : n ≤ m)
include hr h

theorem go (s b x ws) : Ext (E.go P n s b x ws) (Env.go { E with run := r } P m s b x ws) := by
  have words : ∀ k, Env.words { E with run := r } k = E.words k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Env.words, Env.words, ih]
  induction n generalizing m s b x ws with
  | zero => exact Ext.stop _
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have ih := ih (m := m) (by omega)
    rw [Env.go, Env.go]
    refine .then' _ fun _ => ?_
    cases toMsg x.2; · exact .refl _
    cases toVec (u64s ws); · exact .refl _
    refine andThen (hr ..) ?_
    rintro ⟨s, a⟩
    cases a with
    | Draw k b => dsimp only; rw [words]; exact .then' _ fun _ => ih ..
    | Ask a => exact .then' _ fun _ => andThen (.refl _) fun _ => ih ..
    | Echo a => exact ih ..
    | Return a => exact .refl _
    | _ => exact andThen (.refl _) fun _ => ih ..

theorem play (C : Codec G RG) {A A' : timed.Adv G RG (Option α)} (a : Ext A A') (s) :
    Extends (fun o => o.1 = none ∨ o.2 = none) (A.sim (serve n E P C) s) (A'.sim (serve m { E with run := r } P C) s) := by
  have k : ∀ q s, Extends (·.2 = none) (answer n E P C q s) (answer m { E with run := r } P C q s) := by
    rintro q (_ | s); exacts [.pure _, (go hr h ..).map _ (by rintro _ rfl; rfl)]
  refine a.sim (dead := (· = none)) ?_ ?_ s
  · rintro ((_ | _) | _) _ rfl o g
    · obtain ⟨_, -, rfl⟩ := gives_map.1 g; rfl
    · rw [serve] at g; split at g
      · obtain ⟨_, -, rfl⟩ := gives_map.1 g; rfl
      · cases (show (_, none) = o from g); rfl
    · cases (show (_, none) = o from g); rfl
  · rintro ((_ | _) | _) s
    · exact .refl _
    · rw [serve, serve]; split; exacts [.refl _, k (.inl _) s]
    · exact k (.inr _) s

theorem feeds (ms s) : Ext (feed n E P ms s) (feed m { E with run := r } P ms s) := by
  induction ms generalizing s with
  | nil => exact .refl _
  | cons x ms ih => exact andThen (go hr h ..) fun _ => (ih _).omap _

omit hr

theorem layer (L : Layer G RG G' RG' κ κ' α β) {d e} (hd : d ≤ e) {A A' : κ → timed.Adv G RG (Option α)}
    (a : ∀ k, Ext (A k) (A' k)) (k) : Ext (run n d L A k) (run m e L A' k) := by
  have hr : ∀ {α} b (f : Code α), Ext ((layerAt n L).run b f) ((layerAt m L).run b f) := fun b f => by
    cases b; exacts [(tree f h _).subst _, (compile ((tree f h _).subst _)).subst _]
  have fin : ∀ ms d s e, d ≤ e → Ext (finish n L ms d s) (finish m L ms e s) := fun ms d s => by
    fun_induction finish n L ms d s with
    | case1 x ms d s ih => exact fun e he => by rw [finish]; exact andThen (go hr h ..) fun o => (ih o e he).omap _
    | case2 d s ih =>
      rintro (_ | e) he; · omega
      rw [finish]
      exact andThen (go hr h ..) fun o => by split; exacts [.refl _, (ih o e (by omega)).omap _]
    | case3 => exact fun _ _ => Ext.stop _
  refine andThen (go hr h ..) fun o => (play hr h _ (a _) _).bind ?_ ?_
  · rintro ⟨_ | _, _ | _⟩ (e | e) _ g <;> first | exact Eq.symm g | cases e
  · rintro ⟨_ | _, _ | _⟩; exacts [.refl _, .refl _, .refl _, (fin _ _ _ _ hd).omap _]

theorem machines_ext {S X RX o dec enc cf cx x} {A A' : Forger S} (a : ∀ k, Ext (A k) (A' k)) :
    Ext (@machine S X RX n o dec enc cf cx x A) (machine m o dec enc cf cx x A') := by
  have hr : ∀ {α} b (f : Code α), Ext ((tableAt n (omuProgram cf cx) dec enc).run b f)
      ((tableAt m (omuProgram cf cx) dec enc).run b f) := fun b f => (tree f h _).subst _
  refine compile (Ext.omap (andThen (go hr h ..) fun o => (play hr h _ (a _) _).bind ?_ ?_) _)
  · rintro ⟨_ | _, _ | _⟩ (e | e) _ g <;> first | exact Eq.symm g | cases e
  · rintro ⟨_ | _, _ | _⟩; exacts [.refl _, .refl _, .refl _, feeds hr h ..]
end

theorem forgers_ext {P C N} (id cx conf) {n m d e} (h : n ≤ m) (hd : d ≤ e) :
    let M := forgers (P := P) (C := C) (N := N) n d id cx conf; let M' := forgers (N := N) m e id cx conf
    (∀ i A k, Ext (M.omu i A k) (M'.omu i A k)) ∧ (∀ α u i A k, Ext (M.prf (α := α) u i A k) (M'.prf u i A k)) ∧
      ∀ u i A k, Ext (M.pw u i A k) (M'.pw u i A k) :=
  have one : ∀ i {A A'}, Ext A A' → ∀ k, Ext (oneKey (N := N) n d id cx i A k) (oneKey m e id cx i A' k) :=
    fun _ _ _ a => layer h _ hd (layer h _ hd fun _ => a)
  ⟨fun i _ => one i (.refl _), fun _ _ i _ => one i (layer h _ hd (fun _ => .refl _) _),
    fun _ i _ => one i (layer h _ hd (fun _ => layer h _ hd (fun _ => .refl _) _) _)⟩

/-- For the forgers that the layers make of any adversary: a machine that returns on every path is the same program at all
larger bounds. The machines `onB`, `onUV` and `onPrf` are instances of `omuMachine`. -/
theorem unreached {P C N} (id cx conf) {n d} (hn : Env.fuel ≤ n) (hd : 2 ^ 128 ≤ d) :
    let M := machines (P := P) (C := C) (N := N) id cx conf; let M' := forgers (N := N) n d id cx conf
    let Same (F F' : Forger (C.suite N)) := ∀ X (RX : X → Type), (∀ x, Nonempty (RX x)) → ∀ o dec enc cf cx x t,
      (omuMachine (RX := RX) o dec enc cf cx x F).Runs t → machine n o dec enc cf cx x F' = omuMachine o dec enc cf cx x F
    (∀ i A, Same (M.omu i A) (M'.omu i A)) ∧ (∀ α u i A, Same (M.prf (α := α) u i A) (M'.prf u i A)) ∧
      ∀ u i A, Same (M.pw u i A) (M'.pw u i A) := by
  intro M M' Same
  have k : ∀ {F F'}, (∀ k, Ext (F k) (F' k)) → Same F F' := fun a X RX r o dec enc cf cx x t h => by
    have e := machines_ext (X := X) (RX := RX) (o := o) (dec := dec) (enc := enc) (cf := cf) (cx := cx) (x := x) hn a
    rw [at_bounds.1] at e
    refine e.eq ?_ fun a g e => by simpa [e] using Bound.gives h g
    rintro ((_ | _) | x); exacts [⟨()⟩, ⟨0⟩, r x]
  have e := forgers_ext (N := N) id cx conf hn hd
  rw [at_bounds.2] at e
  exact ⟨fun i A => k (e.1 i A), fun α u i A => k (e.2.1 α u i A), fun u i A => k (e.2.2 u i A)⟩

end Sylvanite.Witness.Bounds
