import Graupel.Keygen.Quantum.Proof.Early.Top
/-! # The compiler and the guard pass calls -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Function Finset Common MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Moulin.Engine (Setup Face Crs)
open Join (serve_weight netMark)

/-! ## The calls of the ideal tosses -/
section
variable {P : Plan} (z : Tosses.State P)
theorem plain_look (x : Hash P) : Law.Plain (fun _ => true) (Lifted.look z x) 2 := by
  cases x <;> simp only [Lifted.look]
  · cases z.com _; exacts [⟨rfl, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩, trivial]
  · cases z.toss _; exacts [⟨rfl, two_pos, fun _ => trivial⟩, trivial]
  · cases z.crs _; exacts [⟨rfl, two_pos, fun _ => trivial⟩, trivial]
theorem calls_look (x : Hash P) : Law.Calls (fun _ => true) (Lifted.look z x) 2 := (plain_look z x).calls
theorem calls_list {Q ι β : Type} {R : Q → Type} {o : Q → Bool} {f : ι → Prog Q R β} {a : ℕ} (hf : ∀ x, Law.Calls o (f x) a) (l : List ι) :
    Law.Calls o (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact Hop.calls_le (hf x) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp; ring_nf; omega)
theorem calls_total (s k r) (l : List P.Id) (m) : Law.Calls (fun _ => true) (Lifted.total (Lifted.look z) s k r l m) (l.length * 2) := by
  induction l generalizing m with
  | nil => trivial
  | cons j l ih => exact Hop.calls_le (calls_look z _) (fun _ => Hop.calls_ite (ih _) trivial) (by simp; omega)
theorem calls_expand (s m) : Law.Calls (fun _ => true) (Lifted.expand (Lifted.look z) s m) 4 :=
  Hop.calls_add (m := 2) (calls_look z _) fun _ => Law.calls_map.2 (Hop.calls_ite (calls_look z _) trivial)
theorem calls_opening (s j k c v u) : Law.Calls (fun _ => true) (Lifted.opening s j k c v u z) (P.N * 2) := fun r _ pad _ => by
  refine Hop.calls_ite (Hop.calls_le (m := 0) (calls_list (a := 2) (fun i => Law.calls_map.2 (Hop.calls_ite (Law.calls_map.2 (calls_look _ _))
    (Law.calls_mono (Hop.calls_one _) one_le_two))) _) (fun _ => trivial) ?_) trivial
  rw [length_sort]; exact Nat.mul_le_mul_right _ (P.few s)
theorem calls_ideal (x : Tosses.Call P) : Law.Calls (fun _ => true) (Lifted.ideal x z) (P.N * 2 + 4) := by
  cases x with
  | G x => exact Law.calls_map.2 (Law.calls_mono (calls_look z x) (by omega))
  | commit s j =>
    rw [Lifted.ideal]; split
    · trivial
    · exact Hop.calls_ite (fun _ _ r _ => Hop.calls_le (p := Lifted.look z (.commit s j r)) (m := 0) (calls_look z _) (fun _ => trivial) (by omega))
        fun _ _ => trivial
  | reveal s j k =>
    rw [Lifted.ideal]; split
    exacts [trivial, fun v _ u _ => Law.calls_mono (calls_opening z s j k _ v u) (by omega), trivial]
  | read s k r =>
    refine Hop.calls_le (m := 4) (calls_total z s k r _ 0) (fun m => ?_) (by rw [length_sort]; have := P.few s; omega)
    cases m with
    | none => trivial
    | some m =>
      dsimp only; split
      exacts [Hop.calls_ite trivial (Law.calls_map.2 (calls_expand z ..)), Law.calls_map.2 (calls_expand z ..)]
end

variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {c : F.Q → Bool} (L : Limits)

/-! ## The channel code moves the parties twice at most -/
theorem ops_tested (i e d x tags) : (tested i e d x tags : MoulinUnaided.EngineWire.Code F Γ _).Calls Sum.isLeft 0 :=
  Prog.Calls.map (Join.calls_mapM (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
theorem ops_prim (x : Prim Γ) : (prim (F := F) x).Calls Sum.isLeft 0 := ⟨le_rfl, fun _ => trivial⟩
theorem ops_op (x : Op F) : (op (Γ := Γ) x).Calls Sum.isLeft 1 := ⟨le_rfl, fun _ => trivial⟩
theorem ops_hear (i d r sum tags e) : (hear i d r sum tags e : MoulinUnaided.EngineWire.Code F Γ _).Calls Sum.isLeft 0 := by
  cases e with
  | none => trivial
  | some e =>
    refine (ops_tested i e d _ _).bind_le (b := 0) (fun ok => .ite (.ite ?_ ?_) trivial) le_rfl
    · refine (ops_prim _).bind_le (b := 0) (fun v => ?_) le_rfl
      cases v with
      | none => trivial
      | some v => exact .ite ((ops_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
    · exact .ite ((ops_prim _).bind_le (b := 0) (fun _ => trivial) le_rfl) trivial
theorem ops_emit (i) (d : Moulin.Engine.Digest G) (m : Said G) : (emit i d m : MoulinUnaided.EngineWire.Code F Γ _).Calls Sum.isLeft 0 := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → MoulinUnaided.EngineWire.Code F Γ (MoulinUnaided.EngineWire.Message Γ)} (hk : ∀ y, (k y).Calls Sum.isLeft 0) :
      Prog.Calls Sum.isLeft ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
    Prog.Calls.bind_le (Join.calls_mapM (fun j => by exact ops_prim _) _) hk le_rfl
  have last {k : List Moulin.Engine.Dealt → MoulinUnaided.EngineWire.Code F Γ (MoulinUnaided.EngineWire.Message Γ)} (hk : ∀ y, (k y).Calls Sum.isLeft 0) :
      Prog.Calls Sum.isLeft (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
    Prog.Calls.bind_le (Join.calls_mapM (fun j => by exact ops_prim _) _) hk le_rfl
  refine .ite ((ops_prim _).map.bind_le (b := 0) (fun x => ?_) le_rfl) ?_
  all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
theorem ops_wire (W) (x : Move F Γ) (w : Desk G) : (wire L W x w).Calls Sum.isLeft 2 := by
  cases x with
  | base x => exact ((ops_op _).mono one_le_two).map
  | G x => exact ((ops_prim _).mono zero_le_two).map
  | key n i j k => exact ((ops_prim _).mono zero_le_two).map
  | start j t =>
    refine Prog.Calls.bind_le (p := op .look) (ops_op _) (b := 1) (fun l => ?_) le_rfl
    generalize w.matrices L W t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((ops_op _).bind_le (b := 0) (fun m => by cases m <;> trivial) le_rfl) trivial
  | begin k ns =>
    refine Prog.Calls.bind_le (p := op .look) (ops_op _) (b := 0) (fun l => ?_) one_le_two
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · refine .ite (Prog.Calls.bind_le (Prog.Calls.map (Join.calls_mapM (fun e => ?_) _)) (b := 0) (fun _ => trivial) le_rfl) trivial
      exact .ite (ops_prim _).map trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind_le (p := op .look) (ops_op _) (b := 1) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((ops_hear ..).bind_le (b := 1) (fun y => ?_) le_rfl) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (ops_op _).bind_le (b := 0) (fun m => ?_) le_rfl
    cases m with
    | none => trivial
    | some m => exact (ops_emit ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  | pass k v tags =>
    refine Prog.Calls.bind_le (p := op .look) (ops_op _) (b := 1) (fun l => ?_) le_rfl
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((ops_tested ..).bind_le (b := 1) (fun _ => .ite (ops_op _).map trivial) le_rfl) trivial

/-! ## The compiler -/
theorem calls_inNet {o : Moulin.Engine.Move F → Bool} {b : Bool} {p : Net F β} {n} (h : p.Calls o n) :
    Law.Calls (Sum.elim o fun _ => b) (inNet (Γ := Γ) p) n :=
  Joined.via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h.law
theorem calls_inCells {o : Moulin.Engine.Move F → Bool} {p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans β} {n} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim o fun _ => true) (inCells (F := F) p) n :=
  Joined.via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
/-- The calls of the channel code that cost calls of oracles, and those that cost moves in the network. -/
def heavy (c : F.Q → Bool) (x : Op F ⊕ Prim Γ) : Bool := codeMark c x || onPrim isStep x
def busy (x : Op F ⊕ Prim Γ) : Bool := x.isLeft || Join.mark (fun _ => false) true x
theorem heavy_compiling (S : Crs (naming L G).N) (y : Op F ⊕ Prim Γ) (z) :
    Law.Calls (Sum.elim (netMark c false) fun _ => true) (compiling L S (.inl y) z) (260 * (heavy c y).toNat) := by
  have away (y : Op F ⊕ Prim Γ) : Law.Calls (Sum.elim (netMark c false) fun _ => true) (inNet (Γ := Γ) (EngineWire.compiling L S y z))
      (260 * (heavy c y).toNat) := calls_inNet ((Join.calls_compiling (b := c) (t := false) L S y z).mono (by
    rcases y with (_ | _ | _ | _ | _) | _ | _ | _ | _ | (_ | _ | _ | _) | _ <;> first | exact Nat.zero_le _ | exact Nat.mul_le_mul (by decide) (by simp [heavy, codeMark, onPrim, Join.mark])))
  rcases y with y | y
  · exact away (.inl y)
  cases y with
  | toss y =>
    refine Law.calls_map.2 ?_
    rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact calls_inCells (calls_ideal _ _)
    rw [tossing]
    split
    · exact Hop.calls_le (n := 0) (calls_inNet (Join.calls_move _ le_rfl)) (fun _ => Hop.calls_le (n := 0) (calls_inNet (Join.calls_move .look le_rfl))
        (m := 256) (fun _ _ _ _ _ => calls_inCells (calls_opening (P := Γ.plan) _ _ _ _ _ _ _)) le_rfl) (show 0 + 256 ≤ 260 * 1 by decide)
    · exact calls_inCells (calls_ideal _ _)
  | _ => exact away (.inr _)
theorem busy_compiling {o : Moulin.Engine.Move F → Bool} (S : Crs (naming L G).N) (y : Op F ⊕ Prim Γ) (z) :
    Law.Calls (onBelow o) (compiling L S (.inl y) z) (2 * (busy y).toNat) := by
  have one (x : Moulin.Engine.Move F) : (move x).Calls o 1 := .call_one _
  have cells {β : Type} (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans β) {n} : Law.Calls (onBelow o) (inCells (F := F) p) n :=
    Law.calls_mono (calls_side p) (Nat.zero_le _)
  rcases y with y | y
  · refine calls_inNet (Prog.Calls.map (a := 2) ?_)
    cases y with
    | start j t W => exact (one _).bind (b := 1) fun _ => (one _).bind (b := 0) fun _ => trivial
    | step c r held v y =>
      refine (one _).bind (b := 1) fun m => (one _).bind (b := 0) fun l => ?_
      generalize l[c]? = y
      rcases y with _ | ⟨i, d, e⟩ <;> trivial
    | _ => exact ((one _).mono one_le_two).map
  cases y with
  | toss y =>
    refine Law.calls_map.2 ?_
    rcases y with y | _ | ⟨⟨s, e⟩, i, d⟩ | _ <;> try exact cells _
    rw [tossing]
    split
    · exact Hop.calls_add (m := 1) (calls_inNet (one _)) fun _ => Hop.calls_add (m := 0) (calls_inNet (one _)) fun _ _ _ _ _ => cells _
    · exact cells _
  | tag => exact calls_inNet (Prog.Calls.map (.ite trivial (Prog.Calls.sample _ _).map))
  | encrypt => exact calls_inNet (Prog.Calls.map (.ite trivial (Prog.Calls.sample _ _).map))
  | _ => trivial
theorem host_move (S : Crs (naming L G).N) (W) (m : Move F Γ) (w z) : (wiring L W (.inl m) w).serve (compiling L S) z =
    (wire L W m w).serve (fun y z => compiling L S (.inl y) z) z := by
  rw [wiring, serve_via]
  exact congrArg (Prog.serve · _ z) (funext₂ fun y z => serve_call _ (Sum.inl y) z)
theorem passes_compiler : Passes (compiler α F Γ L) (askMark c) (netMark c false) 2 1040 8 := by
  refine passes_of_wide ?_
  refine ⟨fun x u hx => ?_, ⟨fun _ => True, fun _ => trivial, fun x u hx _ => ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun x u hx _ => ?_, fun _ _ _ => trivial⟩
  · rcases x with (y | _ | _ | _ | _ | y | _) | y <;> try cases hx
    · exact ⟨.ask (.inl (.base y)) .ret, ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩
    · refine ⟨inCells (Lifted.look u.2.2.2.toss y), leans_side (plain_look _ y), ?_⟩
      simp only [wide]
      rw [host_move, wire, serve_map]
      erw [serve_call]
      simp only [compiling, tossing, Lifted.ideal, inCells, via_map, Functor.map_map]
      rfl
    · refine ⟨inCells (part (Lifted.look u.2.2.2.toss) y), leans_side ?_, ?_⟩
      · rcases y with ⟨p | m, i⟩ <;> exact (_root_.Quantum.plain_map _).2 (plain_look _ _)
      · refine (congrArg ((fun r => (r.1.1, u.1, r.1.2, r.2)) <$> ·) (bind_pure_comp (fun r : Asked F Γ (.inr y) × _ => ((r.1, u.2.1), r.2))
          (compiling L u.1 (.inr y) u.2.2))).trans ?_
        simp only [compiling, Functor.map_map]
        rfl
  all_goals
    rcases x with x | _
    swap; · exact absurd rfl hx
    refine Law.calls_iff.1 (Law.calls_map.2 ?_)
    rw [host_move]
  · refine serve_weight (k := 260) (n := 4) (heavy_compiling L _) (calls_or (n := 0) (n' := 4) (fun _ => Bool.or_eq_true_iff.1) (wire_quiet L _ x _ hx)
      (Law.calls_mono (calls_wire (a := 0) (b := 0) (c := 1) (fun x => by simp) L _ x _).law ?_)) _
    have := Bool.toNat_le (isMessage x); omega
  · refine serve_weight (k := 2) (n := 4) (busy_compiling L _) (calls_or (n := 2) (n' := 2) (fun _ => Bool.or_eq_true_iff.1) (ops_wire L _ x _).law
      (Law.calls_mono (Join.calls_wire L _ x _).law ?_)) _
    cases x <;> simp [Join.weight]

/-! ## The guard -/
section
variable {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
theorem keeps_via (p : Prog Q' R' β) (T : Tab V) : (p.via fun y => .ask (.inl y) .ret).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_keeps (p : Prog (Q ⊕ Z) (Two R V) β) (s : σ) (T : Tab V) : (p.serve (keeps ν) T).serve h s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (past h) s).serve (keeps ν) T := by
  induction p using Prog.induction_do generalizing s T with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, ih]
    rcases x with x | z
    · simp only [keeps, past, serve_map, serve_call, keeps_via, bind_map_left]
    · simp only [past, Prog.serve, keeps]; split <;> rfl
end
variable (Φ : Wider Γ)
theorem run_guarding (A : Links.Cut.Cutter F Γ α) : (guarding Φ).run A = Links.Cut.guarded Φ A := funext fun x => by
  rw [Links.Cut.guarded, aside, serve_map, serve_keeps, serve_map, serve_serve_pair, Layer.run, aside]
  simp only [Functor.map_map, serve_map]
  erw [pure_bind, bind_pure_comp, serve_map, Functor.map_map]
theorem reads_padded (x b) : (Links.Cut.padded (F := F) Φ x b).Calls Sum.isRight 255 := by
  rcases x with x | p
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine Prog.Calls.map ((Prog.Calls.via (o := Sum.isRight) (k := 1) (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_).mono (one_mul 255).le)
  have ps (y : Move F Γ) {n} : (Named.pass y).Calls Sum.isRight n := ⟨Nat.zero_le _, fun _ => trivial⟩
  rcases x with x | y
  swap; · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  cases x with
  | reply k r held sum tags =>
    simp only [Named.padding]
    split
    · refine calls_dite (fun e => Prog.Calls.bind_le (b := 0) (Prog.Calls.map (EngineWire.calls_mapM (a := 1) (fun j => Prog.Calls.map ?_) _))
        (fun _ => (ps _).map) ?_) (ps _).map
      · exact .ite trivial ⟨le_rfl, fun _ => trivial⟩
      · rw [length_sort, card_erase_of_mem e.1]
        have := (card_le_card subset_union_left).trans e.2.2
        omega
    · exact (ps _).map
  | _ => exact (ps _).map
theorem calls_past {o : Move F Γ ⊕ Small Γ → Bool} {b : Bool} (y) (w) : Law.Calls (Sum.elim o fun _ : Read G => b)
    (past (V := fun _ => Wide.Ans Γ) Links.Cut.guard y w) (1 * (Sum.elim (onBelow o) (fun _ => b) y).toNat) := by
  rw [one_mul]
  rcases y with y | y
  exacts [Joined.via_calls (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (Apart.BySession.calls_guard o y w).law, ⟨le_rfl, fun _ => trivial⟩]
theorem passes_guarding : Passes (guarding (α := α) Φ) (onBelow (askMark c)) (askMark c) 0 255 1 := by
  refine ⟨fun x u hx => ?_, ⟨fun _ => True, fun _ => trivial, fun x u hx _ => ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun x u hx _ => ?_, fun _ _ _ => trivial⟩
  · rcases x with ((y | _ | _ | _ | _ | y | _) | y) | _ <;> try cases hx
    exacts [⟨.ask (.inl (.inl (.base y))) .ret, ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩, ⟨.ask (.inl (.inl (.G y))) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩,
      ⟨.ask (.inl (.inr y)) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩]
  all_goals refine Law.calls_iff.1 (Law.calls_map.2 ?_)
  · refine serve_weight (k := 1) (n := 255) calls_past (calls_or (n := 0) (n' := 255) (o := onBelow (onBelow (askMark c))) (o' := Sum.isRight) ?_
      (Law.calls_mono (Apart.BySession.calls_step Φ (fun _ _ _ _ _ _ => rfl) x _).law (by simpa using hx)) (reads_padded Φ x _).law) _
    rintro (_ | _) e; exacts [.inl e, .inr rfl]
  · exact serve_weight (k := 1) (n := 1) calls_past
      (Law.calls_mono (Apart.BySession.calls_step Φ (o := (!askMark c ·)) (fun _ _ _ _ _ _ => rfl) x _).law (Bool.toNat_le _)) _
theorem named : Named := fun α H o T N C R Γ Φ L => by
  rw [mark_eq, Program.Quantum.mark_eq]
  exact ⟨passes_compiler L, run_guarding Φ, passes_guarding Φ⟩
end Graupel.Keygen.Quantum.Early
