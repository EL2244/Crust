import NistP.Small.Extra.Calls
import NistP.Small.Extra.Portable
import NistP.Small.Rust.Twice
import NistP.Small.Check.Crate
/-! # The further calls on secrets in the crate, as rustc lowers it: the callers of driver.rs (part of the statements), and soundness of the check -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig Poly DT)
open NistP.SmallBase.Words.Modulus (Gives)
set_option maxHeartbeats 400000

/-- EXTRA_WORDS, and room for an Extra -/
def programRoom := 8200
def extraRoom := 128

/-- The objects, as in Rust.layout, and the curve; any words come from in + any on, 8192 of them again and again.  G's secret tables are the words from in + 72 on, if they are given. -/
def laid (D : Dump) (curve : List ℕ × List ℕ) (pad strings secret any objects : ℕ) : String :=
  let (first, gap) := (pad + (8 - pad) % 8, (8 - D.words 0 % 8) % 8)
  let unknown (x : String) (n : ℕ) := s!"  for (int j = 0; j < {n}; j += 8192) copy(fastp_at(W, B, {x}) + j, in + {any}, {n} - j < 8192 ? {n} - j : 8192);\n"
  s!"  uint64_t W[{32 + Llvm.room + 8 + Rust.curveRoom + Rust.ownWords + Rust.workSize + extraRoom + programRoom + 16384}];
  uint8_t B[{16384 + strings}];
  W[0] = {objects}, W[1] = {8 * (32 + Llvm.room)}, W[2] = 0, W[22] = 0;
  uint64_t store = fastp_born(W, B, {8 * (pad + Rust.curveRoom)}, 0), c = fastp_born(W, B, {8 * Rust.ownWords}, 0), w = fastp_born(W, B, {8 * Rust.workSize}, 0);
  uint64_t e = fastp_born(W, B, {8 * extraRoom}, 0), words = fastp_born(W, B, {8 * programRoom}, 0), g = fastp_born(W, B, 64, 0), *given = fastp_at(W, B, g), *base = fastp_at(W, B, store + {8 * first});
{unknown "store" (pad + Rust.curveRoom)}{unknown "e" extraRoom}{unknown "words" programRoom}  copy(fastp_at(W, B, c), curve_words, {Rust.ownWords}), copy(base, programs, {Rust.used D});
  copy(base + {curve.2.length + D.words 0 + gap}, in + 72, {secret});
  given[0] = c, given[1] = w, given[2] = e, given[3] = words, given[4] = 0, given[5] = 0, given[6] = 0, given[7] = 0;\n"
/-- From in + j on come the set of routines, in the curve and at word k of the Extra, CPU, but for the bits of mask, which are those of value, and those of PACE (below 16), MODE and CHOICE (119, 129, 169) that are free. -/
def loosened (k mask value : ℕ) (free : List ℕ) (j : ℕ) : String :=
  s!"  uint64_t *at = fastp_at(W, B, c), *to = fastp_at(W, B, e);\n  at[111] = in[{j}], to[{k}] = in[{j}], at[223] = (in[{j + 1}] & {2 ^ 32 - 1 - mask}u) | {value}u;\n" ++
    String.join (([119, 129, 169].filter free.contains).zipIdx.map fun x => s!"  at[{114 + x.1}] = in[{j + 2 + x.2}]{if x.1 = 119 then " & 15" else ""};\n")
/-- The words of a curve that depend on cpu: the set, CPU, PACE, MODE and CHOICE -/
def loose : List ℕ := [111, 223, 233, 243, 283]
def curveArrays (curve : List ℕ × List ℕ) : String := Rust.declared ++ array "curve_words" curve.1 ++ array "programs" curve.2

/-- As Form.caller, for function a with n bytes of digests, on an Extra with the words extra.1 whose programs are extra.2; loose is as loosened.  If shown, the work area follows the output. -/
def Form.crate (F : Form) (D : Dump) (curve extra : List ℕ × List ℕ) (loose : ℕ → String) (pad a n : ℕ) (shown : Bool) (objects : ℕ) : String :=
  curveArrays curve ++ array "extra_words" extra.1 ++ array "more" extra.2 ++ s!"int fastp_{F.name}(const uint64_t *in, uint64_t *out) \{
{laid D curve pad ((F.arrays.map (·.2.1)).sum + F.bytes) F.secret (F.restAt + 8) objects}  copy(fastp_at(W, B, e), extra_words, {extra.1.length}), copy(fastp_at(W, B, words), more, {extra.2.length});
{loose (F.restAt + 8)}  uint64_t {String.join (F.arrays.map fun x => s!"{x.1} = fastp_born(W, B, {x.2.1}, 1), ")}o = fastp_born(W, B, {F.bytes}, 1);
  uint8_t made[{8 * cellsOf F.bytes}] = \{0}, *own = fastp_bytes(W, B, o);
  unpack(own, in + {F.outAt}, {F.bytes}), {Rust.toWork s!"in + {F.workAt}"};\n" ++
  String.join (F.arrays.zipIdx.map fun (x, j) => s!"  given[{4 + j}] = {x.1};\n" ++ String.join (x.2.2.map fun (p, v, k) => s!"  unpack(fastp_bytes(W, B, {x.1} + {p}), in + {v}, {k});\n")) ++ s!"  given[7] = o;
  int status = (int)fastp_rust(W, B, {D.form.size / 66}, g, {16 + a}, {n}u, 0, 0, 0);
  for (int i = 0; i < {F.bytes}; i++) made[i] = own[i];
  for (int i = 0; i < {cellsOf F.bytes}; i++) out[i] = packed(made + 8 * i);
  if ({shown.toNat}) {Rust.ofWork s!"out + {cellsOf F.bytes}"};
  return status;
}\n"
def Form.shownCrate (F : Form) : Sum := { F.entry with objs := [⟨8, 8 * F.inputs, false⟩, ⟨8, 8 * (cellsOf F.bytes + Rust.workSize), true⟩] }

/-- Curve::extend on room words.  Inputs: the work area, any words, then those of loose.  Results: k words of the Extra, n words of its programs, and the status; fastp_probe has zeros, but for the set 77. -/
def extendCrate (D : Dump) (curve : List ℕ × List ℕ) (pad room k n objects : ℕ) : String :=
  curveArrays curve ++ s!"int fastp_extending(const uint64_t *in, uint64_t *out) \{
{laid D curve pad 0 0 Rust.workSize objects}  {Rust.toWork "in"};
  uint64_t *at = fastp_at(W, B, c);
{String.join (loose.zipIdx.map fun x => s!"  at[{x.1}] = in[{Rust.workSize + 8192 + x.2}];\n")}  int status = (int)fastp_rust(W, B, {D.form.size / 66}, g, 32, 0, {room}, 0, 0);
  copy(out, fastp_at(W, B, e), {k}), copy(out + {k}, fastp_at(W, B, words), {n});
  return status;
}
int fastp_probe(uint64_t *out) \{ uint64_t zeros[{Rust.workSize + 8200}] = \{0}; zeros[{Rust.workSize + 8192}] = 77; return fastp_extending(zeros, out); }\n"
def extendingCrate (n : ℕ) : Sum := ⟨"fastp_extending", [.arr 0 true false, .arr 1 false true], [⟨8, 8 * (Rust.workSize + 8200), false⟩, ⟨8, 8 * n, true⟩], false, true, 0, none⟩
/-- The call ends with these words, where word k is the set of the curve, and the status 0. -/
def wanted (extra : List ℕ × List ℕ) (k : ℕ) : List Isa.Atom := ((extra.1 ++ extra.2 ++ [0]).map fun v => Isa.Atom.c (.ofNat 64 v)).set k (.n (Rust.workSize + 8192))
def ExtendsCrate (P : Program) (l : List Isa.Atom) : Prop :=
  SmallBase.Words.Acts P (extendingCrate l.dropLast.length) fun x y => y = Fn.eval ⟨fun _ _ => [], fun _ _ => True⟩ ⟨Rust.workSize + 8200, [], l⟩ x
/-- The curves differ in the words of loose alone, and in the number that the object of their programs and tables has. -/
def Alike (a : List ℕ × List ℕ) (l : List (List ℕ × List ℕ)) : Bool :=
  let bare (h : List ℕ) := [293, 295, 297].foldl (fun h j => h.set j (h.getD j 0 % 2 ^ 32)) (loose.foldl (·.set · 0) h)
  l.all fun b => bare a.1 == bare b.1 && a.2 == b.2

variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- A status of 0, or of 1 with zeros -/
def Shaped (bytes : ℕ) (out : List (List ℕ)) : Prop := out.headD [] = [0] ∨ out = refusal bytes

/-- As covered, for a text that branches once more, on the status. -/
theorem last_extra {R : C.S} {P T} {aids : List Fn} {jobs lanes le r A} {K : Key} {means inl laws known fine early late p} {E : Trees} {G : Form} {given stops secrets} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ E.bt A true = early ∧ E.bt A false = late) (h : ready D P K G.runs r = true)
    (c : Together inl P rules ((jobs.map (·.sum) ++ outsides D G.runs r).filter p) G.entry (context A le means laws (keyed (infos D G.runs r)) known) given
      (lastAims late.paths (aims G.bytes fine stops secrets early late)) (bothEnds late.paths (cellsOf G.bytes)))
    {ι Q} (H : Decided E C D R ι G.bytes secrets Q) (sig : stops = true → (ι 5).length = D.form.size ∧ (ι 6).length = D.form.size) (sh : ∀ o, Q o → Shaped G.bytes o) : Answers C D R X P G given ι Q := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fr, k⟩, low⟩ := h
  subst k
  rw [← D.consts_key] at S
  obtain ⟨more, mo, ws, hs', c, tw⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := e
  intro Y f J control O m args v ld I pw giv
  obtain ⟨F, t, G', GT, -, hs, op⟩ := world hr.symm U wf fr O
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D G.runs _)) S rfl hl G' (hb F GT) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  replace V := V.also (L.inlines G') mo
  have good (w) (hw : w ∈ ws) : w.Good P Y F G.entry := (c w hw).1.good t rules_ok fun u hu => hs u (List.mem_filter.1 hu).1
  obtain ⟨q, w, e⟩ := twice_ways (fun w hw => (c w hw).2) tw
  rw [E.bt_paths] at e
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := over_paths H sig (A := fun _ => A) (fun _ _ => V) giv (σ := fun π => (w π).at F v) (rev := fun π => (w π).rev) (outs := fun π => turnedOut π.length (w π).π (w π).outs) (base := fun π => (w π).base)
    fun π hπ => ⟨(good _ (List.mem_of_getElem? (e π hπ).2.1)).sats v, Fn.nodes_in F (w π).fn v, (e π hπ).2.2⟩
  obtain ⟨res, s, call⟩ := twice_call good (e π hπ).1 (e π hπ).2.1 ld I pw lt oc s1 s2 (sh o ans)
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

/-- The same over the portable machine -/
theorem last_plain {R : C.S} {P T jobs lanes le A} {means inl laws early late p} {E : Trees} {G : Form} {given secrets} (hl : le = X.le)
    (hb : ∀ F, Gives F T → ∀ e ∈ lanes, Small.Means X (ideal C R) (F.fn e.1) e.2.1 e.2.2) (U : Units P T jobs) (L : Lawful T lanes means inl laws) (S : Atoms.ordered A = true)
    (e : E.bt A true = early ∧ E.bt A false = late) (known : secrets.all (fun s => (rows s.2).any (·.1 < rawBase)) = true)
    (c : Together inl P rules ((jobs.map (·.sum)).filter p) G.entry (context A le means laws .nil (numbered [])) given
      (lastAims late.paths (plainAims G.bytes D.form.size (D.constant 4) secrets early late)) (bothEnds late.paths (cellsOf G.bytes)))
    {ι Q} (H : Decided E C D R ι G.bytes secrets Q) (sh : ∀ o, Q o → Shaped G.bytes o) : AnswersPlain C X P G given ι Q := by
  obtain ⟨more, mo, ws, hs', c, tw⟩ := c
  obtain ⟨rfl, rfl⟩ := e
  intro Y m args v ld I pw giv
  obtain ⟨F, t, G', hs⟩ := U.world
  have V := L.valid (D := D) (R := R) (runs := .nil) (⟨S, [], rfl, nofun⟩ : Stocked D.consts A _) rfl hl G' (hb F G') (by simp)
  replace V := V.also (L.inlines G') mo
  have good (w) (hw : w ∈ ws) : w.Good P Y F G.entry := (c w hw).1.good t rules_ok fun u hu => hs Y u (List.mem_filter.1 hu).1
  obtain ⟨q, w, e⟩ := twice_ways (fun w hw => (c w hw).2) tw
  rw [E.bt_paths] at e
  obtain ⟨π, hπ, lt, ks, o, oc, s1, s2, ans⟩ := plain_paths H (List.all_eq_true.1 known) (fun _ _ => V) giv (σ := fun π => (w π).at F v) (rev := fun π => (w π).rev) (outs := fun π => turnedOut π.length (w π).π (w π).outs) (base := fun π => (w π).base)
    fun π hπ => ⟨(good _ (List.mem_of_getElem? (e π hπ).2.1)).sats v, Fn.nodes_in F (w π).fn v, (e π hπ).2.2⟩
  obtain ⟨res, s, call⟩ := twice_call good (e π hπ).1 (e π hπ).2.1 ld I pw lt oc s1 s2 (sh o ans)
  exact call.mono fun v m' ⟨a, b, y, e, r⟩ => ⟨a, b, y, ⟨o, e ▸ s, ans⟩, r⟩

omit rt in
theorem shaped {a n d k h x y o} (ha : a ∈ [6, 8, 9]) (q : Answer C n d k h x y a o) : Shaped (outBytes C.bytes a n) o := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp only [Answer] at q <;> split at q
  · obtain ⟨_, _, _, _, _, rfl⟩ := q; exact .inl rfl
  · exact .inr q
  · obtain ⟨_, _, _, rfl⟩ := q; exact .inl rfl
  · exact .inr q
  · obtain ⟨_, _, _, rfl⟩ := q; exact .inl rfl
  · exact .inr q

/-- The ways for the paths: those that end with a run branch on its status (a choice). -/
def ways (early : BT) (l : List (List Bool)) : List (List Bool) := l.flatMap fun π => if (early.along true π).any (·.2.isEmpty) then [π ++ [false], π ++ [true]] else [π]

end NistP.Small.Extra
