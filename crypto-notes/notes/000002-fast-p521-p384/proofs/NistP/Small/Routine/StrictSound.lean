import NistP.Small.Check.Routine
import NistP.Small.X86.StrictSound
import NistP.Kernel.For.Stub
import NistP.Kernel.Written
/-! # The stubs of the programs with routines under Strict and Ordered -/
namespace NistP.Small.X86.Routine
open Isa Isa.Core Isa.X86 Isa.Sym

/-- Not trusted: as Kernel.toForget, but the word CHOICE, 400 bytes behind PACE, is kept. -/
def toForget (p : Program) : Trie Nat := (·.1) <| (p.code.zipIdx.drop ((p.labels.find? (·.1.startsWith "stub_")).map (·.2)).get!).foldl (init := (.nil, 0)) fun (t, d) (i, k) =>
  match i.mn, i.ops with
  | .s .ret, _ => (t.set k 0, d)
  | .s .repStosq, _ => (t.set k 1, d)
  | .s .mov, [.mem m, .r 11 64] => (t, m.disp + 400)
  | .s .mov, [.mem m, .r 10 64] => (if m.disp == d && d != 0 then t else t.set k 1024, d)
  | _, _ => (t, d)

/-- Not trusted: as Kernel.Flat.visitsB, but the zero in rbp, which goes into addresses, and offsets in vectors are not forgotten, and all that meets no known value is. -/
def blind' (i : Instr) : Bool := Kernel.Flat.blind i && i.mn != .v .vpsrldq && !i.ops.contains (.r 5 64)
open NistP.Kernel Isa.Kernel NistP.Kernel.Flat in
def visits (H : Trie Nat) (code : Trie Instr) (ms : Trie (Mn × Micro)) (D : Trie (Trie W)) (C : Strict.Cfg) (isF : Instr → Bool) (n : Nat) (x : X) : List (Nat × Nat × Bool) := Id.run do
  let mut (y, count, known) : X × Std.HashMap Nat Nat × Std.HashSet Nat := (x, {}, {})
  for _ in [0:n] do
    count := count.insert y.1.pc (count.getD y.1.pc 0 + 1)
    let some z := slowB H .nil code ms D C isF y | break
    if let some (_, μ) := ms.get y.1.pc then if Nat.land y.1.regs.busy (readsOf μ) != 0 || Nat.land z.1.1.regs.busy (maskOf (μ.sets.map (·.1)) 0) != 0 then known := known.insert y.1.pc
    y := z.1
  let b := (count.toList.filter fun e => 1 < e.2 && ((code.get e.1).any blind' || !known.contains e.1)).map fun e => (e.1, 0, true)
  let L := (b.mergeSort (·.1 ≥ ·.1)).foldl (addB code ms D C isF) .nil
  let mut (z, more) : Z × Std.HashMap Nat Nat := ((x, 0, []), {})
  for _ in [0:n] do
    let S := z.1.1
    if let (some (_, μ), none, true) := (ms.get S.pc, L.get S.pc, decide (1 < count.getD S.pc 0)) then
      let k := Nat.land S.regs.busy (readsOf μ)
      if clear k S.regs.zero = 0 then more := more.insert S.pc k
    let some w := stepB H L code ms D C isF z | return []
    z := w
  return (b ++ more.toList.map fun e => (e.1, e.2, false)).mergeSort (·.1 ≥ ·.1)

section
open NistP.Kernel Isa.Kernel NistP.Kernel.Flat Lean Elab Meta
variable {d : List Data} {g : Sig} {e m r : Nat}

theorem lineOf_entry : Flat.lineOf (light d { g with entry := e } m r) = Flat.lineOf (light d g m r) := by
  have ev (i R l x) : evalT (light d { g with entry := e } m r) i R l x = evalT (light d g m r) i R l x := by induction x <;> simp only [evalT, *] <;> rfl
  have st (i R l x o) : setsT (light d { g with entry := e } m r) i R l x o = setsT (light d g m r) i R l x o := by induction x generalizing o <;> simp only [setsT, *]
  have me (D i R j x) : memOf (light d { g with entry := e } m r) D i R j x = memOf (light d g m r) D i R j x := by unfold memOf; simp only [funext (ev _ _ _)]; rfl
  funext D f i z j μ; simp only [Flat.lineOf, ev, st, me]

theorem rows_entry {code D isF} : ∀ {l pc}, RowsB code D (light d g m r) isF pc l → RowsB code D (light d { g with entry := e } m r) isF pc l
  | [], _, h => h
  | _ :: _, _, h => ⟨lineOf_entry.symm ▸ h.1, h.2.1, rows_entry h.2.2⟩

/-- Rows and blocks for all stubs that differ from g in the entry only; H is what they forget. -/
def Tables (p : Program) (g : Sig) (_H : Trie Nat) (L : Trie (List (Bool × Line))) (K : Blocks) : Prop := (∀ r ∈ [8, 24, 40, 56], RowsAt p g 64 r Isa.Core.Instr.isLfence L) ∧ Flat.Made L K

theorem tables_rule {p g' g n code ms D S H ps L bs K} (_ : Hint g' g) (_ : Hint (stepsOf p g 64 8 100000000) n)
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : Flat.wordsOf p.data = D) (_ : Hint (startB g) S) (_ : Hint (Routine.toForget p) H)
    (_ : Hint (Routine.visits H code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence n (S, (true, false), 0)) ps)
    (h8 : ps.foldl (addB code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence) .nil = L) (h24 : ps.foldl (addB code ms D (light p.data g 64 24) Isa.Core.Instr.isLfence) .nil = L)
    (h40 : ps.foldl (addB code ms D (light p.data g 64 40) Isa.Core.Instr.isLfence) .nil = L) (h56 : ps.foldl (addB code ms D (light p.data g 64 56) Isa.Core.Instr.isLfence) .nil = L)
    (_ : Hint (findBlocks H L code ms D (light p.data g 64 8) Isa.Core.Instr.isLfence n (S, (true, false), 0)).1 bs) (hk : List.foldl (addBlock L) .nil bs = K) : Tables p g H L K := by
  subst hc hm hw hk
  have a {r} (h : ps.foldl (addB _ (Trie.ofList p.code).meanings (Flat.wordsOf p.data) (light p.data g 64 r) Isa.Core.Instr.isLfence) .nil = L) : RowsAt p g 64 r Isa.Core.Instr.isLfence L := h ▸ good_rows ps .nil fun _ => trivial
  exact ⟨by simp only [List.forall_mem_cons]; exact ⟨a h8, a h24, a h40, a h56, nofun⟩, made bs .nil nofun⟩

theorem ordered_of {p g₀ H L K} (T : Tables p g₀ H L K) {g' g r code ms D S k y} (hr : [8, 24, 40, 56].contains r = true) (hg : g' = g) (he : { g₀ with entry := g.entry } = g)
    (hc : Trie.ofList p.code = code) (hm : code.meanings = ms) (hw : Flat.wordsOf p.data = D) (hs : startB g = S) (h0 : g.mx.isNone = true)
    (_ : Hint (Flat.stepsUntil (stepC K H L code ms D (light p.data g 64 r) Isa.Core.Instr.isLfence) (·.1.1.1.done) (((S, (true, false), 0), 0, []), 0)) k)
    (h : iter (stepC K H L code ms D (light p.data g 64 r) Isa.Core.Instr.isLfence) k (((S, (true, false), 0), 0, []), 0) = some y) (hn : Nat.ble y.2 100000000 = true) (hf : finalT g y.1.1.1 = true) :
    ordered p g' r = true := by
  subst hg hc hm hw hs
  have hL : RowsAt p g' 64 r Isa.Core.Instr.isLfence L := fun pc => he ▸ rows_entry (T.1 r (by simpa using hr) pc)
  refine blind_of h0 hf fun s le t => ?_
  simp only [finalT, Bool.and_eq_true] at hf
  exact (iterC_sound hL T.2 hf.1.1.1.1 (Nat.le_of_ble_eq_true hn) (x := (((startB g', (true, false), 0), 0, []), 0)) ⟨s, trivial, fun n => absurd rfl n⟩ h).2 _ le t

/-- The premises of a rule, in their order -/
def premises (l : List MVarId) : MetaM Unit := M.run do
  for h in l do if !(← h.isAssigned) && (← isProp (← h.getType)) then unsafe kernelDecide h
elab "tables " x:ident p:term:max g:term:max : command => Command.liftTermElabM <| roomy do
  let (e, t) ← closed (← `(@tables_rule $p $g)) none
  let (a, _, t) ← forallMetaTelescope t
  premises (a.toList.map (·.mvarId!))
  addDecl <| .thmDecl { name := (← getCurrNamespace) ++ x.getId, levelParams := [], type := ← instantiateMVars t, value := ← instantiateMVars (mkAppN e a) }
elab "ordered_by " x:ident : tactic => withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  noAsync
  let e ← Tactic.elabTerm (← `(@ordered_of _ _ _ _ _ $x)) none
  Tactic.liftMetaFinishingTactic fun g => do premises (← withReducible <| g.apply e { newGoals := .all })
end

open NistP.Kernel Isa.Kernel in
/-- What all stubs reach is gone through once. -/
theorem named_of {p : Program} {name g T M n} (t : T = Trie.ofList p.code) (c : iter (closedStep T M) n 0 = some n ∧ (T.get n).isNone = true)
    (h : (g.stack % 16 == 0 && g.stack < 2 ^ 32 && g.args.length ≤ 6 && p.labels.lookup name == some g.entry && M.testBit g.entry) = true) : named p name g = true := by
  simp only [named, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  subst t
  have hM : ∀ i x, p.code.toArray[i]? = some x → closedAt M i x = true := fun i x hx => by
    have l : p.code.length ≤ n := by simpa using c.2
    have := closed_all c.1 i (Nat.zero_le _) (by have := (Array.getElem?_eq_some_iff.1 hx).1; simp at this; omega)
    rwa [Trie.get_ofList, show p.code[i]? = some x by simpa using hx] at this
  simp only [Isa.Core.Program.forSecrets, Array.all_eq_true', Bool.not_eq_true', Bool.and_eq_false_imp]
  intro x hx hs
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  simp only [Array.size_zip, Nat.lt_min] at hi
  simp only [Array.getElem_zip] at hs ⊢
  have := reachFrom_sub hM [g.entry] (p.code.toArray.map fun _ => false) (by simpa using h.2) (fun _ e => by simp [Array.getElem?_replicate] at e) i (by rw [Array.getElem?_eq_getElem hi.2, hs])
  have c := hM i _ (Array.getElem?_eq_getElem hi.1)
  simp only [closedAt, this, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at c
  exact c.1

def Kept (env : Env) (p : Program) (field : String) (i : Nat) (r : Run) : Prop :=
  PublicStrict env p (Stub.name field i) (Stub.args r) (room r) (fun _ _ _ => True) ∧ PublicOrdered env p (Stub.name field i) (Stub.args r) (room r) (fun _ _ _ => True) true

theorem kept_sound {env p code labels d field i r} {G : Calls} (hl : Loaded env (Stub.more p code labels)) (hp : ∀ i x, G.pre i x) (hu : ∀ u ∈ d.uses, u.Valid env p G)
    (s : Stub.joins (Stub.more p code labels) d (stub (Stub.more p code labels) field i r) = true) (h : named (Stub.more p code labels) (Stub.name field i) (stub (Stub.more p code labels) field i r) = true)
    (q : ∀ k ∈ [8, 24, 40, 56], ordered (Stub.more p code labels) (stub (Stub.more p code labels) field i r) k = true) :
    Kept env (Stub.more p code labels) field i r := by
  simp only [named, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨o, l⟩, f⟩ := h
  replace o : Strict.checkOrder Isa.Core.Instr.isLfence (Stub.more p code labels) (stub (Stub.more p code labels) field i r) 64 100000000 true := by
    simp only [Strict.checkOrder, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne]
    exact ⟨⟨⟨by decide, o.2⟩, o.1.2⟩, fun k hk => if e : k ∈ [8, 24, 40, 56] then .inr (q k e) else .inl (by have := o.1.1; simp at e; omega)⟩
  have S : SysV env (Stub.more p code labels) (stub (Stub.more p code labels) field i r) fun _ _ _ => True := by
    unfold Stub.joins at s
    obtain ⟨x, s⟩ := foundOk_elim s
    match x, s with
    | .ok j, s =>
      simp only [Stub.sysOk, Option.any_eq_true, Bool.and_eq_true] at s
      obtain ⟨x, e1, y, e2, ⟨k1, k2⟩, k⟩ := s
      have u (u) (h : u ∈ Stub.uses (Stub.more p code labels) d) := Stub.more_valid (code := code) (labels := labels) (hu u (List.mem_reverse.1 (List.mem_filter.1 h).1))
      refine Abi.sysV_of_cases 16 rfl (by decide) fun r a b => ?_
      rw [show r = 8 by omega]
      exact Abi.sysVAt_of_check (n := 0) (check_sound hl e1 u) (check_sound hl e2 u) k fun _ => ⟨calls_pre hp k1 _, fun _ _ => ⟨calls_pre hp k2 _, fun _ _ => trivial⟩⟩
  exact ⟨⟨_, l, Strict.strict_of_check hl S (Strict.check_of_checkOrder o), f⟩, _, l, Strict.ordered_of_check hl S o, f⟩

theorem kept_at {env p code labels d field i r q} {G : Calls} (e : Stub.more p code labels = q) (hl : Loaded env (Stub.more p code labels)) (hp : ∀ i x, G.pre i x) (hu : ∀ u ∈ d.uses, u.Valid env p G)
    (s : Stub.joins q d (stub q field i r) = true) (h : named q (Stub.name field i) (stub q field i r) = true) (o : ∀ k ∈ [8, 24, 40, 56], ordered q (stub q field i r) k = true) :
    Kept env (Stub.more p code labels) field i r := by subst e; exact kept_sound hl hp hu s h o

end NistP.Small.X86.Routine
