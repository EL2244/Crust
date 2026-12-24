import NistP.Small.Extra.Text
import NistP.Small.Extra.Api
import NistP.Small.Text.Survey
/-! # multiply, check_point, public_keys8, sign8 and multiples over the assembly (statement) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig RTree Poly DT)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- Call a with digests of n bytes answers as the specification says. -/
def Called (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (G : Form) (a n : ℕ) : Prop :=
  ∀ ι d k h x y r, Strings C D.consts ι n d k h x y r a → Answers C D R X P G (given D a n) ι (Answer C n d k h x y a)

def trees (K : Consts) (a n : ℕ) : Trees where
  tree e := fun S => api S K a n e
  natural e := fun H => api_map K H a n e
  same := by
    unfold api
    split <;> first | rfl | (split <;> rfl)
  tests S π := by
    unfold api
    split
    · rcases π with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩⟩ <;> rfl
    · rfl
    · cases π <;> rfl
    · split <;> cases π <;> rfl
    · rfl

def secrets (a : ℕ) : List (ℕ × Side) := if a = 6 then [(0, .bad (.inp 0))] else if a = 8 then [(0, .bad8 (.inp 0))] else if a = 9 then [(0, .bad8 (.inp 0)), (1, .bad8 (.inp 1))] else []
def fits (C : Curve) (a n : ℕ) : Bool := a ∈ [6, 7, 8, 9, 10] && (a != 9 || n ≤ longest C.bits && 8 * min n C.bytes ≤ C.bits) &&
  (a != 10 || n ∈ [2, 3, 6] && C.n < 256 ^ C.bytes && (List.range' 1 (n - 1)).all fun j => 2 ^ place C.bits n j < C.n)

theorem bad8_of {R : C.S} (o : D.consts.Of C R) {b : Bytes} (l : b.length = 8 * C.bytes) (v : ¬ ∀ i < 8, InRange C (part C.bytes b i)) : Bad8 D (values b) := by
  have sz : D.form.size = C.bytes := o.size
  obtain ⟨j, hj, v⟩ := by simpa only [not_forall, exists_prop] using v
  refine ⟨by rw [values, List.length_map, l, sz], j, hj, ?_⟩
  rw [sz, values, ← List.map_drop, ← List.map_take, show D.constant 4 = C.n from o.n]
  exact (bigEndian_values _).symm ▸ v

theorem decided {R : ℕ} (ok : D.Ok C R) (apart : Bool) {a n ι d k h x y r} (f : fits C a n = true) (I : Strings C D.consts ι n d k h x y r a) :
    Decided (trees (D.consts apart) a n) C D R ι (outBytes C.bytes a n) (secrets a) (Answer C n d k h x y a) := fun ι' e => by
  have o := ok.of apart
  replace I : Strings C (D.consts apart) ι n d k h x y r a := ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7⟩
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at f
  refine (api_real o (ok.writable 2 (by decide)) f.1.1 (I.congr o e) (fun c _ => (f.1.2.resolve_left (not_not.2 c)).2) fun c => by
    have := f.2.resolve_left (not_not.2 c); exact ⟨this.1.1, this.1.2, this.2⟩).imp_right fun ⟨t, q, bad⟩ => ⟨t, q, ?_⟩
  rcases bad with ⟨rfl, v⟩ | ⟨c, v⟩ | ⟨⟨rfl, -⟩, v⟩
  · obtain ⟨e, l⟩ := I.scalar rfl
    refine ⟨(0, .bad (.inp 0)), by simp [secrets], fun ι'' ρ s => ?_⟩
    simp only [Side.Holds, DT.eval, s 0 (by decide), Bad, e, bigEndian_values]
    exact ⟨by rw [values, List.length_map, l]; exact o.size.symm, (show D.constant 4 = C.n from o.n) ▸ v⟩
  · obtain ⟨e, l⟩ := I.scalars (by rcases c with rfl | ⟨rfl, -⟩ <;> simp)
    exact ⟨(0, .bad8 (.inp 0)), by rcases c with rfl | ⟨rfl, -⟩ <;> simp [secrets], fun ι'' ρ s => by simp only [Side.Holds, DT.eval, s 0 (by decide), e]; exact bad8_of (ok.of false) l v⟩
  · obtain ⟨e, l⟩ := I.nonces rfl
    exact ⟨(1, .bad8 (.inp 1)), by simp [secrets], fun ι'' ρ s => by simp only [Side.Holds, DT.eval, s 1 (by decide), e]; exact bad8_of (ok.of false) l v⟩

/-- STATUS: if the checks on paths pass, the call over the assembly answers as the specification says. -/
theorem called {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le r A} {K : Key} {means inl laws known fine early late a n} {G : Form} (hl : le = X.le)
    (hb : ∀ F, SmallBase.Words.Modulus.Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ (trees (K.consts false) a n).bt A true = early ∧ (trees (K.consts false) a n).bt A false = late)
    (h : (ready D P K G.runs r && fits C a n && G.bytes == outBytes C.bytes a n) = true)
    (c : Covered inl P rules (taken (a != 7 && a != 10) (jobs.map (·.sum) ++ outsides D G.runs r)) G.entry late.paths (context A le means laws (keyed (infos D G.runs r)) known) (given D a n)
      (aims G.bytes fine false (secrets a) early late)) : Called C D R X P G a n := fun ι d k h' x y r I => by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have kk : D.consts = K.consts false := by
    have := h.1.1; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  exact covered hl hb U hr wf L S e h.1.1 c (h.2 ▸ kk ▸ decided ok false h.1.2 I) nofun

/-- The paths, or with a last test of the status (a search) -/
def left (E : Trees) : List (List (List Bool)) := let l := paths (E.tree false unit); [l, l.flatMap fun π => if π.all id then [π ++ [true], π ++ [false]] else [π]]

/-- What the checks are given, found on samples (a search): program, dump, form, trees, inputs, whether set_bytes is taken whole, stops, secrets -/
def survey (hunt : Plot.Hunt) (le : ℕ → ℕ → Bool) (means : Trie (ℕ × List Lane)) (inl : Trie Fn) (jobs : List Job) (r : ℕ) (D : Dump)
    (l : List (Program × Form × Trees × List Given × Bool × Bool × List (ℕ × Side))) : Stocks :=
  Text.survey <| l.map fun (P, G, E, given, setting, stops, secrets) =>
    let tree (look) (S : Sig (Option Poly) (Option DT)) (e) := BT.of look (E.tree e (lift (cap S)))
    .mk hunt (context {} le means .nil (keyed (infos D G.runs r)) .nil) (·.ok inl 4 means) given (pathEnv P rules (taken setting (jobs.map (·.sum) ++ outsides D G.runs r)) G.entry) G.entry
      fun look S => ((tree look S false).paths, aims G.bytes (bitsAny look (Expect.fine S) 0) stops secrets (tree look S true) (tree look S false))

end NistP.Small.Extra
