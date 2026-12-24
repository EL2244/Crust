import MoulinHelped.Model.Bytes.UniformCap
import MoulinHelped.Proof.UniformRelay.CapRelay
import MoulinHelped.Proof.UniformRelay.One
open MoulinHelped.OnBytes.KemSolverCalls MoulinHelped.OnBytes.SolverCalls MoulinHelped.UniformRelay.Approved
noncomputable section
namespace MoulinHelped.UniformRelay.Cap
open Classical Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count MoulinHelped.ByteMove.YCount MoulinHelped.UniformRelay.Approved
open MoulinHelped.OnBytes.KemSolverCalls (ends_map ends_right ends_under)
open Common (Layer Nothing onBelow)
open Common.Hop (tools)
open Common.Hop (spends_mono)
open Common.Hop.Made (reads_comp)
variable {G : Setup} {α β γ : Type}

abbrev below : StepCall G ⊕ SecretCall G → ℕ := Sum.elim (fun _ => 0) weight
abbrev Weighs (p : Low G β) (n : ℕ) : Prop := WSpends below p n fun _ _ => True
theorem w_bind {p : Low G β} {f : β → Low G γ} {a b n : ℕ} (h : Weighs p a) (u : ∀ x, Weighs (f x) b) (l : a + b ≤ n) :
    Weighs (p >>= f) n := wspends_up (wspends_bind.2 ((wspends_add (c := b) h).imp fun x _ m => wspends_up (u x) m)) l
theorem w_two {δ : Type} {p : Low G β} {q : Low G γ} (f : β → γ → δ) {a b : ℕ} (h : Weighs p a) (h' : Weighs q b) :
    Weighs (f <$> p <*> q) (a + b) :=
  w_bind (p := f <$> p) (f := fun g => g <$> q) (wspends_map'.2 h) (fun _ => wspends_map'.2 h') le_rfl
theorem w_safely (x : SecretCall G) {n : ℕ} (l : weight x ≤ n) : Weighs (safely x) n := ⟨l, fun _ => trivial⟩
theorem w_bare (x : StepCall G) {n : ℕ} : Weighs (bare x) n := ⟨Nat.zero_le _, fun _ => trivial⟩
theorem w_arc (l : Link G) (o i j : Party G) : Weighs (l.streamsFor o i j) 152 := by
  unfold Link.streamsFor
  refine w_bind (b := 0) (wspends_mapM (n := 2 + 2) (fun u => w_two _ ?_ ?_) _) (fun _ => trivial) (by rw [uses_length])
  all_goals
    dsimp only
    split_ifs
    exacts [w_safely _ le_rfl, w_safely _ le_rfl, trivial]
theorem w_seeds (ideal : Bool) (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Weighs (l.discloseSeeds ideal L d) (L.length * 17) :=
  wspends_map'.2 (wspends_mapM (fun c => by exact w_safely _ (by split_ifs <;> simp [weight, cost])) L)
theorem cost_pairs {ι : Type} (a b : ι → StreamId) (c d : ι → Drawn) (L : List ι) :
    ((L.flatMap fun u => [Disclosure.draws (a u) (c u), .draws (b u) (d u)]).map cost).sum = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons u L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]; simp [cost]; omega
theorem w_keys (ideal : Bool) (l : Link G) (keys : Party G → PairStreams × PairStreams) :
    Weighs (l.discloseKeys ideal keys) ((l.task.partners l.party).length * 305) :=
  wspends_map'.2 (wspends_mapM (fun j => by
    refine w_safely _ ?_
    split_ifs
    · simp only [weight, List.map_append, List.sum_append, cost_pairs, uses_length, le_refl]
    · simp [weight]) _)
theorem w_pads (ideal : Bool) (l : Link G) : Weighs (l.pads ideal) (l.task.partyList.length * 4) := by
  refine wspends_map'.2 (wspends_up (wspends_mapM (n := 2 + 2) (fun _ => w_two _ (w_safely _ le_rfl) (w_safely _ le_rfl)) _) ?_)
  refine Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans ?_)
  rw [Finset.length_sort]
  exact Finset.card_erase_le.trans keepers_le
theorem w_repad (ideal : Bool) (l : Link G) : Weighs (l.repad ideal) (l.task.partyList.length * 8) := by
  have two (y j) : Weighs (l.signed y j) (2 + 2) := w_two _ (w_safely _ le_rfl) (w_safely _ le_rfl)
  refine wspends_map'.2 (wspends_up (wspends_mapM (n := 4 + 4) (fun j => w_bind (two _ j) (fun _ => wspends_map'.2 ?_) le_rfl) _) ?_)
  · split_ifs; exacts [two _ j, trivial]
  · rw [Task.partyList, Finset.length_sort, Finset.length_sort]; exact Nat.mul_le_mul_right _ Finset.card_erase_le
def load : Vault G → ℕ
  | .step l .. => (l.task.partyList ++ l.task.receiverList).length * 304 + l.seeds.length * 16
  | .abort l => l.seeds.length * 17 + (l.task.partners l.party).length * 305 | .audit l _ => l.audited.card * 17
  | .fastSign l .. => (l.task.partyList ++ l.task.receiverList).length * 4 | .owed l => l.task.partyList.length * 8 | _ => 0
theorem vault_load (ideal : Bool) (x : Vault G) : Weighs (x.answer ideal) (load x) := by
  cases x with
  | ora z => exact w_bare _
  | count => exact wspends_map'.2 (w_bare _)
  | look => exact wspends_map'.2 (w_bare _)
  | start j t => exact w_bare _
  | sign c ts msg => exact w_bare _
  | peek c r => exact w_bare _
  | owed l => exact w_repad ..
  | fastSign l c ts msg => exact w_bind (b := 0) (w_pads ..) (fun _ => w_bare _) (by simp only [load, List.length_append]; omega)
  | sec y free => exact w_safely _ (by cases y <;> first | exact le_rfl | cases free)
  | step l r p =>
    show WSpends _ (l.runBelow.elim _ _) _ _
    rcases l.runBelow with e | e
    · refine w_bind (b := l.seeds.length * 16) (wspends_mapM (n := 152 + 152) (fun j => w_two _ (w_arc ..) (w_arc ..)) _)
        (fun _ => ?_) (by
          have := (List.length_filter_le (fun j => decide (l.n = 1 ∧ (¬ ideal ∨ j ∈ G.corrupt ∨ j ∈ l.apart))) _).trans
            (List.length_erase_le (l := l.task.partyList ++ l.task.receiverList) (a := l.party))
          simp only [load]; omega)
      have u := wspends_mapM (w := below) (n := 16) (fun y : ℕ × ℕ => w_safely (G := G) (.dither y.1 (l.dither y.2) l.task.roundingRow) le_rfl)
        l.seeds.zipIdx
      rw [List.length_zipIdx] at u
      dsimp only
      split_ifs
      · exact w_bind u (fun _ => w_bind (a := 0) (b := 0) (w_safely _ le_rfl) (fun _ => by exact w_bare _) le_rfl) le_rfl
      · exact w_bind (b := 0) u (fun _ => by exact w_bare _) le_rfl
      · exact w_bind (a := 0) (b := 0) trivial
          (fun _ => w_bind (a := 0) (b := 0) (w_safely _ le_rfl) (fun _ => by exact w_bare _) le_rfl) (Nat.zero_le _)
      · exact w_bare _
    · dsimp only [Sum.elim_inr]; split_ifs
      · exact w_bind (b := 0) (w_pads ..) (fun _ => w_bare _) (by simp only [load, List.length_append]; omega)
      · exact w_bare _
  | abort l =>
    show WSpends _ (match l.runBelow with | .inl e => _ | _ => _) _ _
    rcases l.runBelow with e | e
    · refine w_bind (a := 0) (w_bare _) (fun y => ?_) (Nat.zero_add _).le
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact wspends_up (w_two _ (w_seeds ..) (w_keys ..)) (by simp [load])
    · trivial
  | audit l b => exact wspends_up (w_seeds ..) (by simp [load])

variable (k : Kit G)
theorem low_grows (y : Vault G) (t : (low k).σ) (h : Tidy t.2.1.fixed t.2.2) :
    ByteMove.YCount.Ends (fun r => Tidy r.2.2.1.fixed r.2.2.2 ∧ size r.2.2.1 ≤ size t.2.1 + load y) ((low k).host y t) := by
  refine ends_map ((ends_under ((relay k Win).inner Nothing) (fun t => Tidy t.1.fixed t.2) (size ·.1) (Sum.elim below fun _ => 0)
    (fun y z hz => ?_) (P := fun _ => True) h (ByteMove.wspends_map _ (wspends_via below (vault_load true y)))).mono fun r e => e.2)
  rcases y with (b | x) | e
  · cases b <;> exact fun _ => ⟨hz, le_rfl⟩
  · exact ends_right (ends_via _ (twin_grows k x z hz))
  · exact e.elim
def Filled (j : ℕ) (s : (reducer k Win).σ) : Prop := Count.Inv s.1 ∧ Tidy s.2.2.1.fixed s.2.2.2 ∧ size s.2.2.1 ≤ 2 ^ 19 * j
theorem reducer_fills (hk : k.Ok) (x : ByteMove G) (hx : ¬ x.isOra) (s : (reducer k Win).σ) (j : ℕ) (hs : Filled k j s) :
    ByteMove.YCount.Ends (fun r => Filled k (j + 1) r.2) ((reducer k Win).host x s) := by
  refine ends_map ((ends_under ((low k).inner Nothing) (fun t => Tidy t.2.1.fixed t.2.2) (size ·.2.1) (Sum.elim load fun _ => 0)
    (fun y t ht => ?_) (n := 2 ^ 19) (P := fun a : x.Reply × Wires G => Count.Inv a.2) hs.2.1
    (wspends_via load ((answer_six hk.1 x hx s.1 hs.1).weigh load 0 0 86750 (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num)))).mono fun r e => ⟨e.1, e.2.1, e.2.2.trans ?_⟩)
  · rcases y with y | e
    · exact ends_right (low_grows k y t ht)
    · exact e.elim
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [load, List.length_append] at h1 ⊢ <;> omega
  · rw [Nat.mul_succ]; exact Nat.add_le_add_right hs.2.2 _
theorem reducer_grows {c} {w : ℕ} (hk : k.Ok) (st : (reducer k Win).Steps ByteMove.isOra c (fun s => Count.Inv s.1) w) :
    Grows (reducer k Win) ByteMove.isOra c (Filled k) 0 w fun _ => 0 :=
  ⟨fun _ _ _ => ⟨fun _ m => (nomatch m), ⟨List.nodup_nil, fun _ m => (nomatch m)⟩, le_rfl⟩,
    fun x s j hx hs => (spends_ends (st.host x s hx hs.1) (reducer_fills k hk x hx s j hs)).imp fun _ _ h => h.2,
    fun _ _ _ _ => trivial, fun _ _ h => ⟨h.1, h.2.1, h.2.2.trans (by omega)⟩⟩

section
variable {Q Q₁ I' Q' T : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R' : Q' → Type} {o : Q → Bool} {o₁ : Q₁ → Bool} {o' : Q' → Bool}
def Paced (L : Layer (Party G → Bytes) R α I' R' β) (o : Q → Bool) (o' : Q' → Bool) (data : L.σ → T) (fits : ℕ → T → Prop) (w : ℕ) :
    Prop := ∃ ans c Inv, c 1 = 2 ∧ L.Reads o o' data ans c ∧
  Grows L o (Sum.elim o' fun _ => true) Inv w w (fun _ => w) ∧ ∀ j s, Inv j s → fits j (data s)
theorem grows_mono {I : Type} {L : Layer I R α I' R' β} {c Inv v w f u} (h : Grows L o c Inv v w f) (a : v ≤ u) (b : w ≤ u)
    (e : ∀ j, f j ≤ u) : Grows L o c Inv u u fun _ => u :=
  ⟨fun i => spends_mono (h.first i) a, fun x s j hx hs => spends_mono (h.host x s j hx hs) b,
    fun y s j hs => Law.calls_mono (h.last y s j hs) (e j), h.up⟩
theorem Paced.under {L₀ : Layer (Party G → Bytes) R α (Party G → Bytes) R₁ γ} {L : Layer (Party G → Bytes) R₁ γ I' R' β}
    {data : L.σ → T} {fits w₀ m j w} (h : Hop.ShapedAbove L₀ o o₁ (fun _ => ()) (fun _ => True) id w₀ m j False) (b : Paced L o₁ o' data fits w) :
    Paced (L₀.comp L) o o' (fun s => ((), data s.2)) (fun j d => fits (m + m * j) d.2) (2 * w₀ + (m + 1) * w) := by
  obtain ⟨a, I, r, s₁, s₂, -⟩ := h
  obtain ⟨a', c, I', h2, r', g, f⟩ := b
  refine ⟨_, c, _, h2, reads_comp r r', grows_mono (Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1
    (.of_steps s₁) (.of_steps s₂) g) ?_ ?_ fun _ => ?_, fun j s u => f _ _ u.2⟩
  all_goals rw [h2, show max 1 2 = 2 from rfl, Nat.add_mul]; omega
theorem Paced.counted {L : Layer (Party G → Bytes) R α I' R' β} {data : L.σ → T} {fits fits' : ℕ → T → Prop} {w w' : ℕ} (b : Paced L o o' data fits w)
    (l : w ≤ w') (u : ∀ j d, fits j d → fits' j d) : Approved.Counted L o o' data fits' fun N => w' * (N + 2) := by
  obtain ⟨a, c, I, h2, r, g, f⟩ := b
  exact ⟨a, c, h2, r, Approved.counted_of g (fun j s i => u _ _ (f j s i)) fun N => by nlinarith⟩
end
theorem capped : Approved.Capped := by
  intro G k I' Q' β T R' L o' F data fits hk ⟨_, ⟨a', I, r', s', f', _⟩, _⟩
  obtain ⟨a, r⟩ := reads_reducer k
  have b : Paced ((reducer k Win).comp L) ByteMove.isOra o' (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2))
      (fun N d => entries d.1 ≤ 2 ^ 19 * N ∧ fits d.2) (2 ^ 40 + (2 ^ 30 + 1) * 4522) := by
    refine ⟨_, _, _, rfl, reads_comp r r', grows_mono (Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1
      (reducer_grows k hk (reducer_marks k hk)) (reducer_grows k hk (reducer_moves k hk)) (.of_steps s')) (by norm_num) (by norm_num)
      fun _ => by norm_num, fun j s u => ⟨?_, f' _ u.2⟩⟩
    have := u.1.2.1.length; have := u.1.2.2
    simp only [entries, ByteMove.storeData, size] at *; omega
  have g (α : Type) (aim : α → OnBytes.Aim) := (b.under (leads_map (fun o : Approvals.LayerOutput G α => o.2.1.2) 1)).under
    (leads_approvals k aim 1)
  refine ⟨b.counted le_rfl fun _ _ u => u, fun α aim => (g α aim).counted (by norm_num) fun _ _ u => ⟨u.1.trans (by omega), u.2⟩,
    fun n => ((g _ _).under (leads_meeting k hk n 1)).counted (by norm_num) fun _ _ u => ⟨u.1.trans (by omega), u.2⟩⟩
end MoulinHelped.UniformRelay.Cap
