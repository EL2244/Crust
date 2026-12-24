import MoulinHelped.Witness.PackedOnBytes.PassLow
import MoulinHelped.Witness.PackedOnBytes.PassSpec
import MoulinHelped.Witness.PackedOnBytes.ReachZBytesLap
open Common.Hop MoulinMajority MoulinHelped.ByteMove.PkWit.R5
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit Plain Mute namedOf Keys rosterOf)
open MoulinHelped.Approvals (hashOf)

def d₀ (r : Row) : Pair := ditherOf r (Moulin.Engine.nth (fun _ : Fin 8 => (0 : Stream)))
def dithAt (l : Link Tri) : ℕ → Pair := fun c => if c < l.seeds.length then d₀ l.task.roundingRow else 0
def Packed (t : Task Tri) : Prop := ∃ key K, t = .batch univ key K ∧ K.slots ≠ 0

def Mach2 (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals) (tab : Wit.Tab kit) (h : Bytes → Dig)
    (L : Low2 R5.Below g h) : Prop :=
  Wit.Fair kit tab ∧ (∀ parts, (encode (label "rid" :: parts)).length < 2 ^ 2037 →
    hashOf h "rid" parts = List.ofFn (if parts.getD 1 [] = [4] then rid₂ else rid₁)) ∧
  (∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (raise (Wit.handler kit q m))).support) ∧ (∀ m, L.core m = m.1.2) ∧
  (∃ pk m, (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (raise ((Wit.Γ kit).first ()))).support ∧ R5.Keys pk ∧
    L.core m = .init ∧ 20 ≤ L.room m) ∧
  (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → (l.n = 2 → l.seeds = []) → l.sid = List.ofFn rid₁ →
    (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₁ l.party else fun _ => none } 0
      (if l.n = 23 then wd l.party else 0)).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
  (∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → Packed l.task → l.sid = List.ofFn rid₂ → (l.n = 1 → Marked L m l) →
    (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T₂ l.party else fun _ => none }
      (if l.n = 2 then dithAt l else 0) 0).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
  (∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed g ((StepCall.next e r p).answer (L.core m))).support →
    ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m') ∧
  ∀ (l : Link Tri) m e keys d z, l.runBelow = .inl e → Approvals.Does g (.abort e) (L.core m) (.disclosed keys d) z →
    (∀ x ∈ l.seeds, L.named m x) → (∀ i ∈ l.task.partners l.party, L.named m (l.runs i)) →
    ∃ y m', L.act (.abort l) m (some y) m' ∧ y.length = 64 * (l.seeds.length + (l.task.partners l.party).length)

def Machine2 : Prop := kit.Ok ∧ ∀ (g : Oracles) (T₁ T₂ : Table Tri) (rid₁ rid₂ : Dig) (wd : Sit → Vals), R5.Plain T₁ → Mute T₁ →
  R5.Plain T₂ → (∀ j, wd j ∈ (fixed g drawWideMask).support) → (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 →
  ∃ tab h L, Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L

structure AfterKey (tab : Wit.Tab kit) {g : Oracles} {h : Bytes → Dig} (L : Low2 R5.Below g h) (pk : Sit → Bytes) (key : KeyInfo)
    (w : Wires Tri) (m : R5.Below) : Prop where
  got : R5.OnBytes.Got tab pk w m
  keys : R5.Keys pk
  wire : w.pk = pk ∧ w.committees = [(0, rosterOf pk, R5.OnBytes.yOf h pk)]
  home : key.committee = 0
  links : w.links.length = 5
  recs : ∃ name, name.length = 64 ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧ ∀ j, ∃ keys, (j, name, key, keys) ∈ w.stored
  runs : (L.core m).1.runs.length = 5 ∧ (∀ a ∈ (L.core m).1.runs, a.transcript.task = .keygen 0) ∧ (L.core m).1.tables = []
  shares : ∀ j, ∃ v, (j, key, v) ∈ (L.core m).2.stored

def KeyOn2 : Prop := ∃ (g : Oracles) (T₁ : Table Tri) (rid₁ : Dig) (wd : Sit → Vals) (key : KeyInfo), key.committee = 0 ∧ R5.Plain T₁ ∧ Mute T₁ ∧
  (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧ ∀ T₂ rid₂ tab h (L : Low2 R5.Below g h), Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L →
    ∃ pk w m, AfterKey tab L pk key w m

def PassesAt (tab : Wit.Tab kit) (s₀ : Wit.St kit) (key : KeyInfo) : Prop :=
  ∃ (s₁ s₂ : Wit.St kit) (calls₀ calls : List (Σ x : ByteMove Tri, x.Reply)) (c : Sit → ℕ),
  Wit.Path kit tab s₀ calls₀ s₁ ∧ Wit.Path kit tab s₁ calls s₂ ∧
  (∀ x ∈ calls, ∃ (c' : ℕ) (common private' y : Bytes), x = ⟨.reply c' common private', some y⟩) ∧
  (∀ j ∈ Tri.members 0, ∃ l, s₁.1.1.links[c j]? = some l ∧ l.party = j ∧ l.task = packedOn 0 key ∧ l.attempts = 0 ∧ l.n = 16 ∧ l.isOpen) ∧
  (∀ j ∈ (packedOn (G := Tri) 0 key).holders, ∃ l e, s₂.1.1.links[c j]? = some l ∧ l.party = j ∧
    l.task = (packedOn 0 key).afterCommit ∧ l.attempts = 0 ∧ l.n = 17 ∧ l.runBelow = .inr e ∧ l.isOpen ∧ l.fields = [.batched "load" (false, 2816)]) ∧
  (∀ i ∈ leavers (G := Tri) 0 key, ∃ l, s₂.1.1.links[c i]? = some l ∧ l.party = i ∧ l.task = packedOn 0 key ∧ l.attempts = 0 ∧
    l.n = 17 ∧ l.isOpen = false ∧ l.fields = [.echo "locked" l.task.partyList (Packed.dealtTo l.task true)]) ∧
  (∀ i ∈ leavers (G := Tri) 0 key, ∃ common private' y,
    (⟨.reply (c i) common private', some y⟩ : Σ x : ByteMove Tri, x.Reply) ∈ calls ∧
    y.length = 32 * #(packedOn (G := Tri) 0 key).holders) ∧
  (∀ i ∈ leavers (G := Tri) 0 key, ∃ l y s', s₁.1.1.links[c i]? = some l ∧ l.seeds = [] ∧
    Wit.Answers kit tab s₁ (.abort (c i)) (some y) s' ∧ y.length = 64 * (l.task.partners l.party).length) ∧
  ∀ i ∈ leavers (G := Tri) 0 key, ∀ r s', Wit.Answers kit tab s₂ (.abort (c i)) r s' → r = none

def PackOn : Prop := ∀ (g : Oracles) (T₁ : Table Tri) (rid₁ : Dig) (wd : Sit → Vals) (key : KeyInfo), key.committee = 0 →
  ∃ (T₂ : Table Tri) (rid₂ : Dig), R5.Plain T₂ ∧ (List.ofFn rid₁).headD 0 ≠ (List.ofFn rid₂).headD 0 ∧
    ∀ tab h (L : Low2 R5.Below g h), Mach2 g T₁ T₂ rid₁ rid₂ wd tab h L → ∀ pk w m, AfterKey tab L pk key w m →
      PassesAt tab ((w, m.1), m.2) key

theorem path_append {tab : Wit.Tab kit} {s s' s'' : Wit.St kit} {l l'} (p : Wit.Path kit tab s l s') (q : Wit.Path kit tab s' l' s'') :
    Wit.Path kit tab s (l ++ l') s'' := by
  induction p with
  | nil => exact q
  | cons s x r s₁ l s₂ a _ ih => exact .cons _ _ _ _ _ _ a (ih q)
theorem packed_ok {key : KeyInfo} (hk : key.committee = 0) : (packedOn (G := Tri) 0 key).Ok := by
  show (Task.batch (R5.Tri.members 0) key ⟨4, 2, 3, {1, 2, 3}⟩ : Task R5.Tri).Ok
  rw [R5.tri_on_zero]
  have hf : (Task.batch univ key ⟨4, 2, 3, {1, 2, 3}⟩ : Task R5.Tri).f = 1 := by simp [Task.f, Task.committee, R5.Tri, R5.five5]
  refine ⟨by show univ ⊆ R5.Tri.members key.committee; rw [hk, R5.tri_on_zero], ⟨⟨0, by decide⟩, mem_univ _⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · show R5.Tri.minBatch key.committee ≤ #(univ : Finset R5.Sit)
    rw [R5.card_sit]; simp [Setup.minBatch, R5.Tri, R5.five5]
  · show #({1, 2, 3} : Finset ℕ) = 3
    decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_image.2 ⟨⟨0, by decide⟩, mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨1, by decide⟩, mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨⟨2, by decide⟩, mem_univ _, rfl⟩
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 3 = 0 ∨ 2 ≤ 2 ∧ 2 * (Task.f (.batch univ key ⟨4, 2, 3, {1, 2, 3}⟩ : Task R5.Tri) + 2 - 1) + 1 ≤
      #(univ : Finset R5.Sit) ∧ R5.Tri.minBatch (Task.committee (.batch univ key ⟨4, 2, 3, {1, 2, 3}⟩ : Task R5.Tri)) ≤ 3 ∧ 3 ≤ #(univ : Finset R5.Sit))
    rw [hf, R5.card_sit]
    exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by norm_num, by simp [Setup.minBatch, R5.Tri, R5.five5], by norm_num⟩⟩

theorem passes_of (M : Machine2) (K : KeyOn2) (P : PackOn) : Passes := by
  obtain ⟨g, T₁, rid₁, wd, key, home, hP, hM, hw, hK⟩ := K
  obtain ⟨T₂, rid₂, hP₂, hne, hPk⟩ := P g T₁ rid₁ wd key home
  obtain ⟨tab, h, L, mach⟩ := M.2 g T₁ T₂ rid₁ rid₂ wd hP hM hP₂ hw hne
  obtain ⟨pk, w, m, ak⟩ := hK T₂ rid₂ tab h L mach
  obtain ⟨s₁, s₂, calls₀, calls, c, p₀, p, hc, h1, h2, h3, h4, h5, h6⟩ := hPk tab h L mach pk w m ak
  obtain ⟨z, l, f, q⟩ := ak.got
  refine ⟨Tri, kit, tab, pk, s₁, s₂, calls, 0, key, c, M.1, mach.1, ⟨z, _, f, path_append q p₀⟩, p,
    by rw [R5.tri_on_zero, R5.card_sit], by rw [show Tri.corrupt = ∅ from rfl]; exact Finset.disjoint_empty_right _,
    packed_ok home, hc, h1, h2, h3, h4, h5, h6⟩
end MoulinHelped.ByteMove.PkWit.Pass
