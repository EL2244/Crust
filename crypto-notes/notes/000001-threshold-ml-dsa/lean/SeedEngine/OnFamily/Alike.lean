import SeedEngine.OnFamily.Proof
/-! Programs that read two streams alike run alike on them. -/
noncomputable section
namespace SeedEngine.OnFamily.Proof
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] (R : G.Stream → G.Stream → Prop)

/-- The pieces of the wire agree on related streams. -/
def Blind {k : Kind G.H G.σ} (w : G.Wire k) : Prop := ∀ U a b x e, R a b → w.piece U a x e = w.piece U b x e
def BlindForm {k : Kind G.H G.σ} (φ : G.Form k) : Prop := (∀ t ∈ φ.prods, Blind R t.1 ∧ Blind R t.2) ∧ ∀ w ∈ φ.lin, Blind R w

/-- A program with kept and open places alone, with no claim and no link, whose wires and masks agree on related streams. -/
structure Reads (P : G.Program) : Prop where
  role : ∀ p, P.role p = .idle ∨ ∃ S φ, BlindForm R φ ∧ (P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how)
  mask : ∀ p a b, R a b → P.mask p a = P.mask p b
  claim : ∀ c, P.claim c = none
  dealers : P.dealers = ∅
  out : ∀ s o u, P.out s o = some u → Blind R u.wire

variable {R} {P : G.Program} (hP : Reads R P) {t t' : G.Sets → G.Stream} (ht : ∀ U, R (t U) (t' U))
include ht

theorem wire_eq {k : Kind G.H G.σ} {w : G.Wire k} (hw : Blind R w) (o x c l e) : P.wire w o ⟨t, x, c, l⟩ e = P.wire w o ⟨t', x, c, l⟩ e := by
  simp only [Program.wire, fun U y => hw U _ _ y e (ht U)]

theorem linear_eq {k : Kind G.H G.σ} {ws : List (G.Wire k)} (hw : ∀ w ∈ ws, Blind R w) (a o x c l e) :
    P.linear ws a o ⟨t, x, c, l⟩ e = P.linear ws a o ⟨t', x, c, l⟩ e :=
  congrArg List.sum (List.map_congr_left fun w m => by rw [wire_eq ht (hw w m)])

theorem form_eq {k : Kind G.H G.σ} {φ : G.Form k} (hφ : BlindForm R φ) (a o x c l e) :
    P.form φ a o ⟨t, x, c, l⟩ e = P.form φ a o ⟨t', x, c, l⟩ e := by
  rw [Program.form, Program.form, linear_eq ht hφ.2, List.map_congr_left fun w m => by rw [wire_eq ht (hφ.1 w m).1, wire_eq ht (hφ.1 w m).2]]

include hP

theorem masked_eq (p o x c l) : P.masked p o ⟨t, x, c, l⟩ = P.masked p o ⟨t', x, c, l⟩ := by
  simp only [Program.masked, fun U => hP.mask p _ _ (ht U)]

theorem row_eq (r o x c l s v) : P.row r o ⟨⟨t, x, c, l⟩, s⟩ v = P.row r o ⟨⟨t', x, c, l⟩, s⟩ v := funext fun n => by
  cases n with
  | place p =>
    rcases hP.role p with e | ⟨S, φ, b, e | ⟨how, e⟩⟩ <;> simp only [Program.row, e]
    all_goals
      cases P.into (G.sort p) r
      · rfl
      · simp only [Program.formRow, masked_eq hP ht, linear_eq ht b.2]
        rw [List.map_congr_left fun w m => by rw [wire_eq ht (b.1 w m).1, wire_eq ht (b.1 w m).2]]
  | claim n => simp only [Program.row, hP.claim]
  | coin b => cases r <;> rfl
  | layer j i => cases r <;> simp only [Program.row, Program.linkRow, hP.dealers, notMem_empty, false_and, if_false]
  | leaves j => cases r <;> simp only [Program.row, Program.linkRow, hP.dealers, notMem_empty, if_false]

theorem entries_eq (r o x c l s v) : P.entries r o ⟨⟨t, x, c, l⟩, s⟩ v = P.entries r o ⟨⟨t', x, c, l⟩, s⟩ v := by
  funext n; simp only [Program.entries, row_eq hP ht]

theorem batch_eq (r o x c l s v) : P.batch r o ⟨⟨t, x, c, l⟩, s⟩ v = P.batch r o ⟨⟨t', x, c, l⟩, s⟩ v := by
  have : P.products r o ⟨⟨t, x, c, l⟩, s⟩ v = P.products r o ⟨⟨t', x, c, l⟩, s⟩ v := by
    funext n; rw [Program.products, Program.products, entries_eq hP ht]
  rw [Program.batch, Program.batch, this, row_eq hP ht]

theorem folded_eq (r o x c l s v i) : P.folded r o ⟨⟨t, x, c, l⟩, s⟩ v i = P.folded r o ⟨⟨t', x, c, l⟩, s⟩ v i := by
  induction i with
  | zero => exact batch_eq hP ht ..
  | succ i ih => rw [Program.folded, Program.folded, ih]; rfl

theorem blinded_eq (r o x c l s v b) : P.blinded r o ⟨⟨t, x, c, l⟩, s⟩ v b = P.blinded r o ⟨⟨t', x, c, l⟩, s⟩ v b := by
  have nl : ¬ P.Linked := by simp [Program.Linked, hP.dealers]
  have this (i n) : P.tested r o ⟨⟨t, x, c, l⟩, s⟩ v i n = P.tested r o ⟨⟨t', x, c, l⟩, s⟩ v i n := by
    cases i
    · cases r <;> simp only [Program.tested, nl, if_false]
    · simp only [Program.tested, folded_eq hP ht, entries_eq hP ht, batch_eq hP ht]
  simp only [Program.blinded, this]

theorem term_eq (o x c l s v y) : P.term o ⟨⟨t, x, c, l⟩, s⟩ v y = P.term o ⟨⟨t', x, c, l⟩, s⟩ v y := by
  cases y with
  | prog p => rcases hP.role p with e | ⟨S, φ, b, e | ⟨how, e⟩⟩ <;> simp only [Program.term, e]; all_goals rw [form_eq ht b, masked_eq hP ht]
  | level r i m => simp only [Program.term, folded_eq hP ht]; rfl
  | opened r n => simp only [Program.term, folded_eq hP ht]
  | bundle b =>
    have this (p o e) : P.net p o ⟨t, x, c, l⟩ e = P.net p o ⟨t', x, c, l⟩ e := by
      rcases hP.role p with e | ⟨S, φ, b, e | ⟨how, e⟩⟩ <;> simp only [Program.net, e]; all_goals rw [form_eq ht b, masked_eq hP ht]
    simp only [Program.term, this]
  | _ => rfl
omit hP ht

/-- The table with other streams of seeds for the program. -/
abbrev resource (u : G.Table) (w : G.Dg → G.Sets → G.Stream) : G.Table := { u with src := w }

variable {X : G.Profile} {L : G.Live} (hL : Reads R L.req.prog) {u : G.Table} {w : G.Dg → G.Sets → G.Stream} (hw : ∀ n U, R (w n U) (u.src n U))
include hL hw

theorem toward_eq (a j) : L.toward X (resource u w) a j = L.toward X u a j := by
  funext r; simp only [Live.toward, Live.world, blinded_eq hL (hw _)]

theorem result_eq (j) : L.result (resource u w) j = L.result u j := by
  simp only [Live.result, Live.world, Program.mine]
  congr; funext s o
  cases e : L.req.prog.out s o with
  | none => rfl
  | some y => simp only [Option.map_some, wire_eq (hw _) (hL.out s o y e)]

theorem send_eq (j y) : L.send X (resource u w) j y = L.send X u j y := by
  have p : L.padded (resource u w) j y = L.padded u j y := funext fun x => by
    simp only [Live.padded, Live.world, term_eq hL (hw _)]
    cases x with
    | prog p => rcases hL.role p with e | ⟨S, φ, b, e | ⟨how, e⟩⟩ <;> simp only [Program.privately, e] <;> rfl
    | _ => rfl
  have m : L.message (resource u w) j y = L.message u j y := by
    funext z x
    have no : ¬ (L.req.prog.when x = L.view.len + 1 ∧ L.req.prog.owner x = some j) := fun ⟨a, b⟩ => by
      cases x with
      | prog p => rcases hL.role p with e | ⟨S, φ, -, e | ⟨how, e⟩⟩ <;> simp [Program.owner, e] at b
      | nbit | note | kbit | part => simp [Program.when, Program.dealing, hL.dealers] at a
      | _ => cases b
    simp only [Live.message, if_neg no, p]
  simp only [Live.send, m, toward_eq hL hw]
omit hL hw

/-- A step runs alike on streams that the programs of open runs read alike, if reads for other steps show nothing. -/
theorem alike [Subsingleton G.Read] (s : G.Real) (hs : Open (Reads R) s) (k : Option (G.Program → G.Table))
    (e : ∀ P, ∃ w, (reset s s.hid k).table P = resource (s.table P) w ∧ ∀ n U, R (w n U) ((s.table P).src n U))
    (some' : k.isSome = s.known.isSome) (c : G.Call) (hc : ∀ k, c ≠ .fix k) :
    engine X c (reset s s.hid k) = (fun r => (r.1, reset r.2 s.hid k)) <$> engine X c s := by
  choose w e rel using e
  have e : (reset s s.hid k).table = fun P => resource (s.table P) (w P) := funext e
  cases c with
  | fix k => exact absurd rfl (hc k)
  | hash y => rfl
  | store | result => rfl
  | peek i n late =>
    simp only [engine, e, fun (P : G.Program) a b => Subsingleton.elim (P.early a b) (P.early a fun _ => none),
      fun (P : G.Program) a b => Subsingleton.elim (P.late a b) (P.late a fun _ => none)]
    rfl
  | draw i =>
    simp only [engine, show (reset s s.hid k).known = k from rfl, some']
    split_ifs <;> rfl
  | start i x priv =>
    simp only [engine, e]
    cases X.parse x with
    | none => rfl
    | some y =>
      dsimp only
      rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  | join i n y entry =>
    simp only [engine, e, show (reset s s.hid k).runs = s.runs from rfl]
    cases r : s.runs i n <;> try rfl
    rename_i L
    dsimp only
    rw [send_eq (hs i n L (.inl r)) (rel _), Subsingleton.elim (L.req.prog.early i _) (L.req.prog.early i (Program.held i ((s.table L.req.prog).src L.view.rid)))]
    split_ifs
    · simp only [map_bind, map_pure]; rfl
    · rfl
  | reply i n y entry =>
    simp only [engine, e, show (reset s s.hid k).runs = s.runs from rfl]
    cases r : s.runs i n <;> try rfl
    rename_i L
    dsimp only
    split_ifs
    · simp only [map_bind]
      refine congrArg _ (funext fun a => ?_)
      rcases a with _ | v
      · rfl
      · dsimp only
        rw [send_eq (L := { L with view := v }) (hs i n L (.inr r)) (rel _)]
        simp only [map_bind, map_pure]; rfl
    · rfl
  | aside i n p y =>
    simp only [engine, show (reset s s.hid k).runs = s.runs from rfl]
    cases s.runs i n <;> rfl
  | verdict i n y =>
    simp only [engine, e, show (reset s s.hid k).runs = s.runs from rfl]
    cases r : s.runs i n <;> try rfl
    rename_i L
    dsimp only
    rw [toward_eq (hs i n L (.inr r)) (rel _), result_eq (hs i n L (.inr r)) (rel _), apply_ite (Functor.map _)]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl

/-- The layer that names the table `f k` in place of `k`. -/
def relisting (f : G.Table → G.Table) : (c : G.Call) → Prog G.Call (Call.Ans G) (Call.Ans G c)
  | .fix k => call (R := Call.Ans G) (.fix fun P => f (k P))
  | c => call c

/-- **Tables that all programs read alike give one world.** -/
theorem same_reads [Subsingleton G.Read] (hX : ∀ x y, X.parse x = some y → Reads R y.prog) (refl : ∀ a, R a a) (f : G.Table → G.Table)
    (hf : ∀ k, ∃ w, f k = resource k w ∧ ∀ n U, R (w n U) (k.src n U)) {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (real X).law (A.via (relisting f)) = (real X).law A := by
  let abs (u : G.Real × G.oracle.σ) : G.Real × G.oracle.σ := (reset u.1 u.1.hid (u.1.known.map fun k P => f (k P)), u.2)
  have one (u) (hu : Open (Reads R) u.1) : (lawWith (under G.oracle.answer (engine X)) A u).map (fun r => (r.1, abs r.2)) =
      lawWith (fun c t => lawWith (under G.oracle.answer (engine X)) (relisting f c) t) A (abs u) := by
    refine abs_inv abs (Inv := fun u => Open (Reads R) u.1) (fun c u hu => ?_) (fun c u hu r hr => ?_) A hu
    · by_cases h : ∃ k, c = .fix k
      · obtain ⟨k, rfl⟩ := h
        simp only [relisting, lawWith_call, abs, under, engine, lawWith_pure, PMF.pure_map]
        cases e : u.1.known <;> simp [reset, e]
      · have hc : ∀ k, c ≠ .fix k := fun k e => h ⟨k, e⟩
        rw [show relisting f c = call c by cases c <;> first | rfl | exact absurd rfl (hc _), lawWith_call]
        have a := alike (X := X) u.1 hu (u.1.known.map fun k P => f (k P)) (fun P => ?_) (by simp) c hc
        · simp only [abs, under, a]
          rw [map_congr (g := fun r => (r.1, reset r.2 r.2.hid (r.2.known.map fun k P => f (k P)))) (fun r a => by rw [a.1, a.2]) (keeps (X := X) u.1 c hc)]
          refine ext_mean fun φ => ?_
          simp only [mean_map, mean_lawWith_map]
        · cases e : u.1.known with
          | none => exact ⟨_, by simp only [Real.table, reset, e]; rfl, fun _ _ => refl _⟩
          | some k =>
            obtain ⟨w, a, b⟩ := hf (k P)
            refine ⟨(u.1.hid.mix (f (k P))).src, by simp only [Real.table, reset, e, Option.map_some, Option.getD_some, a]; rfl, fun n U => ?_⟩
            simp only [Real.table, e, Option.getD_some, a, Table.mix, pick]
            split_ifs
            exacts [refl _, b n U]
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact lawWith_leaves (open_step hX hu c) _ w hw
  unfold Env.law
  refine bind_congr_support _ fun u hu => ?_
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  have a := congrArg (PMF.map Prod.fst) (one (_, T) (show Open (Reads R) ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused,
    fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩ from fun _ _ _ k => k.elim nofun nofun))
  rw [PMF.map_comp] at a
  exact (congrArg (PMF.map Prod.fst) (lawWith_via (relisting f) A _)).trans a.symm

end SeedEngine.OnFamily.Proof
