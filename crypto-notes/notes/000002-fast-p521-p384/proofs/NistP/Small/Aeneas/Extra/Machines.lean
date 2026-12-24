import NistP.Small.Aeneas.Extra.Fits
import NistP.Small.Aeneas.Join.Chosen64
import NistP.Small.Aeneas.Join.Served64
import NistP.Small.Extra.Quiet
/-! # Further for a field of either machine, under any word CHOICE -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {C : Curve} {R : ℕ} {X : Format C.p} {D : Dump} {cpu c : ℕ} {run : Mach}

/-- What the theorems on a field say of the further runs on the dump E, which names no routines -/
def Extras [Routines] (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) : Prop :=
  (∀ i ∈ wanted E, Serves env p A call C E R X i) ∧ ∀ l ≤ 65, ∃ f, Small.Performs env p A (call ((E.strided l).run 98)) 100 f ∧ ∀ x, Computes C (E.strided l) R X 98 x (f x)

theorem unrouted_with {q : Run → Bool} (h : ∀ (r : Run) l, q { r with consts := l } = q r) (k) : unrouted q { D with constants := k } = unrouted q D := by
  have e (l) : (Dump.strided { D with constants := k } l).run 98 = _ := run_with (D.strided l) k 98
  simp only [unrouted, wanted, e, run_with, h]

/-- The further runs start at the entry of f, and their stacks fit. -/
def seated (f : String) (n : ℕ) (D : Dump) (c : ℕ) : Bool := atop n n && (wanted D).all (fun i => sits f f n c ((D.chosen c).run i)) && (List.range 66).all fun l => sits f f n c (((D.strided l).chosen c).run 98)

theorem Delivers.at86 {f n i v} (h : sits f f n c ((D.chosen c).run i)) (d : Delivers env p sysV (X86.call p (X86.field f)) C (paced (D.chosen c) v) X i) : Delivers env p sysV (at86 p f f n) C (paced (D.chosen c) v) X i := by
  have : Join.at86 p f f n ((paced (D.chosen c) v).run i) = X86.call p (X86.field f) ((paced (D.chosen c) v).run i) := by rw [run_with]; exact at86_eq h v
  exact d.imp fun _ => And.imp_left (this ▸ ·)

theorem further86 [Routines] {f n} (ok : D.Ok C R) (fit : fitsMore D) (st : seated f n D c) (h : ∀ v < 16, Extras env p sysV (X86.call p (X86.field f)) C (D.paced v) R X)
    (ext : Extern env p [sysV] (entry86 p f) n run) : Further C (forCpu (D.chosen c) cpu) X run [109, 119, 129] := by
  simp only [fitsMore, seated, Bool.and_eq_true, List.all_eq_true, List.mem_range] at fit st
  refine x86_further (c₀ := base86 p f f n) (fitMore_chosen c fit.1.1.1) rfl (fun r _ => shaped86 st.1.1 r) (fun v hv => ?_) ext
  have : Supplies env p sysV (X86.call p (X86.field f)) C ((D.chosen c).paced v) X := by
    rw [X86.Routine.paced_chosen]
    exact (Supplies.of (ok_with (fun _ => set_spare rfl) ok) ((cleanMore_with fun _ => set_spare rfl).trans fit.1.1.2) (h v hv).1 (h v hv).2).chosen c (q := X86.routed)
      (fun _ _ n => X86.Routine.call_chosen n c) ((unrouted_with (fun _ _ => rfl) _).trans fit.1.2)
  exact ⟨fun i hi => (this.1 i hi).at86 (st.1.2 i hi), fun l hl => Delivers.at86 (D := D.strided l) (st.2 l (by omega)) (this.2 l hl)⟩

theorem further64 [Routines] {As F k s} (ok : D.Ok C R) (fit : fitsMore D) (hc : Room c s) (fr : A64.frame p % 8 = 0) (len : k.length = D.constants.length)
    (hk : ∀ j ∉ [109, 119], (forCpu D cpu).constants[j]? = k[j]?) (h : ∀ A ∈ As, Extras env p A (A64.call p F) C { D with constants := k } R X)
    (ext : Extern env p As (A64.call p F default).entry (s + 16 + A64.frame p) run) : Further C (forCpu (D.chosen c) cpu) X run [109, 119] := by
  simp only [fitsMore, Bool.and_eq_true] at fit
  have spare (j) (h : j % 10 ≠ 9) : k[j]? = D.constants[j]? := (hk j (by simp; omega)).symm.trans (spare_cpu cpu j h)
  refine a64_further (g := { A64.call p F default with stack := s + 16 + A64.frame p }) (k := k.set 169 c) (fitMore_chosen c fit.1.1.1) (call64_eq ..) free64 same64 paced64
    (shaped64 hc (fun x e => ?_) fr) (by simp [Dump.chosen, len]) (fun j hj => ?_) (fun A hA => ?_) ext
  · simp only [List.getElem?_set, if_true] at e; split at e <;> cases e; rfl
  · have := hk j hj
    by_cases e : j = 169
    · subst e; simp [forCpu, Dump.chosen, List.getElem?_set, len]
    · rw [List.getElem?_set_ne (Ne.symm e), ← this]; simp [forCpu, Dump.chosen, List.getElem?_set, Ne.symm e]
  · exact (Supplies.of (ok_with spare ok) ((cleanMore_with spare).trans fit.1.1.2) (h A hA).1 (h A hA).2).chosen c (q := Run.asksChoice)
      (fun r E n => A64.Routed.call_chosen (D := E) (r := { r with consts := E.constants.zipIdx.map (·.swap) }) n rfl) ((unrouted_with (fun _ _ => rfl) _).trans fit.2)

theorem extras86 [Routines] {F} {l : List ℕ} (w : ∀ i ∈ wanted D, i ∈ l) (a : ∀ v < 16, ∀ i ∈ l, Serves env p sysV (X86.call p F) C (D.paced v) R X i) {Q : ℕ → ℕ → Prop}
    (e : ∀ v < 16, ∀ n ∈ strides, Q v n ∧ Serves8 env p sysV (X86.call p F) C ((D.strided n).paced v) R X) : ∀ v < 16, Extras env p sysV (X86.call p F) C (D.paced v) R X :=
  fun v hv => ⟨fun i hi => a v hv i (w i hi), fun n hn => (e v hv n (List.mem_range.2 (by omega))).2⟩

theorem more64 [Routines] {F s} {l : List ℕ} (ok : D.Ok C R) (fit : fitsMore D) (hc : Room c s) (fr : A64.frame p % 8 = 0) (w : ∀ i ∈ wanted D, i ∈ l)
    (a : ∀ dit ∈ [(0 : W), 1], ∀ i ∈ l, Serves env p (A64.aapcs dit) (A64.call p F) C (A64.inMode D (cpu &&& 280) cpu 0) R X i)
    (e : ∀ dit ∈ [(0 : W), 1], ∀ n ∈ strides, Serves8 env p (A64.aapcs dit) (A64.call p F) C (A64.inMode (D.strided n) (cpu &&& 280) cpu 0) R X)
    (ext : Extern env p abis (entry64 p F) (s + 16 + A64.frame p) run) : Further C (forCpu (D.chosen c) cpu) X run [109, 119] :=
  further64 (k := (A64.inMode D (cpu &&& 280) cpu 0).constants) ok fit hc fr (by simp [A64.inMode]) (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq, ne_comm (a := j)] at hj
      simp [forCpu, A64.inMode, List.getElem?_set, hj])
    (both fun d hd => ⟨fun i hi => a d hd i (w i hi), fun n hn => e d hd n (List.mem_range.2 (by omega))⟩) ext

end NistP.Small.Aeneas.Join
