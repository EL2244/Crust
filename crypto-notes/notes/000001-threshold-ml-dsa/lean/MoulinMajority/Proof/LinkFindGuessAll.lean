import MoulinMajority.Proof.LinkFindGuessCells
import MoulinMajority.Proof.LinkFindPlan
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Tell
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess MoulinMajority.Linking.Mch MoulinMajority.Linking.Keep
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.ByteBlame.Finding
open scoped ENNReal
variable {G : Setup} {α : Type} (k : Kit G) (N : ℕ)

abbrev Try := ℕ × Bytes × Bytes
def one (e : Try) : Mc Bool := .ask (.inr (keyCell e.1 e.2.1)) fun u => .ret (decide (Stream.read u 0 192 = e.2.2))
def Formed (F : Finding.Firsts G) (p : Bytes) : Prop := ∃ y ∈ F, ∃ j, p = encode (keyAt y.2.2 y.2.2.party j)
def Safe' (τ : Flagged G) (T : Tb) : Prop := τ.1.2.misplaced ∨ Known (Formed τ.1.2.firsts) (sh τ.1) T
def tries (τ : Flagged G) : Mark G → List Try
  | .nu l h => if τ.1.2.misplaced ∨ ¬ Batch l.task then [] else l.task.partyList.flatMap fun i => l.task.partyList.flatMap fun j =>
      ((List.range N).filter fun c => c ∉ (sh τ.1).disclosed.map (·.1) ∧ ¬ Formed τ.1.2.firsts (encode (keyAt l i j))).map
        fun c => (c, encode (keyAt l i j), keyHash' l h i j)
  | _ => []
def host : (x : Vault G ⊕ Mark G) → Flagged G × List Try → Mc (Two Vault.Reply Mark.Reply x × Flagged G × List Try)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> hostW k x s.1
  | .inr x, s => .draw x.law fun y => .ret (y, s.1, tries N s.1 x ++ s.2)
theorem note_stays (μ : Watch G) (z s x y) : μ.firsts ⊆ (μ.note z s x y).firsts ∧ (μ.misplaced → (μ.note z s x y).misplaced) ∧
    (¬ (μ.note z s x y).misplaced → μ.Places z s x y) := by
  refine ⟨?_, fun h => by simp [Watch.note, h], fun h => by simpa [Watch.note] using (by simpa [Watch.note] using h : _ ∧ _).2⟩
  cases x with
  | step l r p =>
    simp only [Watch.note]; cases l.runBelow
    · simp only [Sum.elim_inl]; split_ifs
      exacts [List.subset_cons_self .., fun _ m => m, fun _ m => m]
    · exact fun _ m => m
  | sec x ok => cases x <;> exact fun _ m => m
  | _ => exact fun _ m => m
theorem safe_host (x : Vault G) (τ : Flagged G) (T : Tb) (j : Safe' τ T) : Lz lw (hostW k x τ) T fun r => Safe' r.2 := by
  refine .map (.map ?_)
  rcases j with j | j
  · exact fun r _ => .inl ((note_stays ..).2.1 j)
  refine (Lz.serve (J := fun σ => Known (fun p => Formed τ.1.2.firsts p ∨ ∃ y ok, x = .sec y ok ∧ Briefs y p) σ.2.1)
    (fun y σ T a j => known_low k y σ T a j) (allowed_answer x fun y ok e p b => .inr ⟨y, ok, e, b⟩) τ.1.1 T
    fun c p u => (j c p u).imp_right .inl).mono fun r T' u => ?_
  obtain ⟨a, -, b⟩ := note_stays τ.1.2 τ.1.1.1 τ.1.1.2.1 x r.1
  refine or_iff_not_imp_left.2 fun n c p v => (u c p v).imp_right ?_
  rintro (⟨y, m, w⟩ | ⟨_, ok, rfl, n', y, rfl, rfl⟩)
  · exact ⟨y, a m, w⟩
  · obtain ⟨f, m, j', rfl⟩ := b n; exact ⟨f, a m, j', rfl⟩
theorem total_tries (ok : G.Ok) (τ : Flagged G) (T : Tb) (j : Safe' τ T) (x : Mark G) :
    total lw one (tries N τ x) T ≤ (isNu (.inr x)).toNat * (2 ^ 14 * N / 2 ^ 1536) := by
  rcases x with _ | ⟨l, h⟩ | _
  · simp [tries, total]
  swap; · simp [tries, total]
  simp only [tries]; split_ifs with c
  · simp [total]
  obtain ⟨c1, c2⟩ := not_or.1 c; replace c2 := not_not.1 c2; replace j := j.resolve_left c1
  have len : l.task.partyList.length ≤ 128 := by
    rw [Task.partyList, Finset.length_sort]; exact (Finset.card_le_card c2.1.1).trans (card_on ok _)
  have flat {A B : Type} (L : List A) (f : A → List B) (n : ℕ) (h : ∀ a, (f a).length ≤ n) : (L.flatMap f).length ≤ L.length * n := by
    induction L with
    | nil => simp
    | cons a L ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
  refine (List.sum_le_card_nsmul _ (1 / 2 ^ 1536) fun v m => ?_).trans ?_
  · obtain ⟨e, m₁, rfl⟩ := List.mem_map.1 m
    obtain ⟨i, -, m₂⟩ := List.mem_flatMap.1 m₁; obtain ⟨j', -, m₃⟩ := List.mem_flatMap.1 m₂
    obtain ⟨c, m₄, rfl⟩ := List.mem_map.1 m₃
    have u := of_decide_eq_true (List.mem_filter.1 m₄).2
    rw [one, lazy_new _ (by_contra fun n => (j c _ n).elim u.1 u.2)]
    refine le_trans (avg_le_avg fun v _ => ?_) (guess (keyHash' l h i j'))
    rw [lazy_ret]; cases decide (Stream.read v 0 192 = keyHash' l h i j') <;> simp [indB]
  · rw [List.length_map, nsmul_eq_mul, mul_one_div, isNu, Bool.toNat_true, Nat.cast_one, one_mul]
    refine ENNReal.div_le_div_right ?_ _
    have := flat l.task.partyList _ _ fun i => flat l.task.partyList (fun j => ((List.range N).filter fun c => c ∉ (sh τ.1).disclosed.map (·.1) ∧
      ¬ Formed τ.1.2.firsts (encode (keyAt l i j))).map fun c => ((c, encode (keyAt l i j), keyHash' l h i j) : Try)) N fun j => by
        rw [List.length_map]; exact (List.length_filter_le ..).trans (List.length_range).le
    have two : l.task.partyList.length * (l.task.partyList.length * N) ≤ 2 ^ 14 * N :=
      (Nat.mul_le_mul len (Nat.mul_le_mul_right N len)).trans_eq (by ring)
    exact_mod_cast this.trans two
theorem host_step (ok : G.Ok) (x : Vault G ⊕ Mark G) (s : Flagged G × List Try) (T : Tb) (j : Safe' s.1 T) : Lz lw (host k N x s) T fun r T' =>
    Safe' r.2.1 T' ∧ total lw one r.2.2 T' ≤ total lw one s.2 T' + (isNu x).toNat * (2 ^ 14 * N / 2 ^ 1536) := by
  rcases x with x | x
  · exact .map ((safe_host k x s.1 T j).mono fun _ _ u => ⟨u, le_self_add⟩)
  · intro r m
    rw [host, lazyT_draw, PMF.mem_support_bind_iff] at m
    obtain ⟨y, -, m⟩ := m
    rw [lazyT_ret, PMF.mem_support_pure_iff] at m; subst m
    exact ⟨j, by rw [total_append, add_comm]; exact add_le_add le_rfl (total_tries N ok s.1 T j x)⟩
def whole (B : (Party G → Bytes) → Marked G α) : Mc Bool := .draw (unif (Party G → Common.Dig)) fun x =>
  (B fun h => (k.K.gen (x h)).1).serve (host k N) ((((.init, { seeds := x }, {}), {}), false), []) >>= fun r => anyOf one r.2.2
def Hits (g : Fix') (e : Try) : Prop := Stream.read (g (.inr (keyCell e.1 e.2.1))) 0 192 = e.2.2
theorem fixed_any (g : Fix') {L : List Try} (h : ∃ e ∈ L, Hits g e) : fixed g (anyOf one L) true = 1 := by
  induction L with
  | nil => simp at h
  | cons e L ih =>
    have e1 : fixed g (one e) = .pure (decide (Hits g e)) := congrArg PMF.pure (decide_eq_decide.2 Iff.rfl)
    rw [anyOf, fixed_bind, e1, PMF.pure_bind]
    by_cases c : Hits g e
    · simp [c]; exact PMF.pure_apply_self true
    · simpa [c] using ih (by simpa [c] using h)
theorem hits_of {g : Fix'} {τ : Flagged G} {l h} (n : ¬ τ.1.2.misplaced)
    (u : Guessed' g N τ.1.2.firsts ((sh τ.1).disclosed.map (·.1)) l h) : ∃ e ∈ tries N τ (.nu l h), Hits g e := by
  obtain ⟨b, i, mi, j, mj, -, c, lt, ns, nf, e⟩ := u
  have mj' : j ∈ l.task.partyList := by
    have := mem_others (partners_sub (l := { l with party := i }) b.1 mj)
    rwa [show ({ l with party := i } : Link G).task.receiverList = [] from b.news, List.append_nil] at this
  refine ⟨(c, encode (keyAt l i j), keyHash' l h i j), ?_, e⟩
  rw [tries, if_neg (not_or.2 ⟨n, not_not.2 b⟩)]
  exact List.mem_flatMap.2 ⟨i, mem_olds.2 (Finset.mem_inter.1 mi).1, List.mem_flatMap.2 ⟨j, mj', List.mem_map.2 ⟨c,
    List.mem_filter.2 ⟨List.mem_range.2 lt, decide_eq_true ⟨ns, fun ⟨y, m, j', w⟩ => nf y m j' w⟩⟩, rfl⟩⟩⟩
theorem odds_le (g : Fix') (B : (Party G → Bytes) → Marked G α) :
    oddsM k g N B (fun _ τ => τ.2.guess ∧ ¬ τ.1.1.2.misplaced) ≤ fixed g (whole k N B) true := by
  rw [whole, fixed, bind_true]
  refine avg_le_avg fun x _ => ?_
  refine le_trans ?_ (fixed_run g (host k N) (fun _ s => anyOf one s.2) _ _).ge
  refine val_le_rel (fun (τ : Flagged G × Ledger G) (s : Flagged G × List Try) => s.1 = τ.1 ∧
    (τ.2.guess → τ.1.1.2.misplaced ∨ ∃ e ∈ s.2, Hits g e)) ?_ ?_ _ _ _ ⟨rfl, nofun⟩
  · rintro a τ s ⟨-, r⟩
    unfold flag; split_ifs with u
    exacts [(fixed_any g ((r u.1).resolve_left u.2)).ge, zero_le]
  · rintro (x | x) ⟨_, ω⟩ ⟨τ, L⟩ F F' ⟨rfl, r⟩ hF
    · simp only [onMach, kept, host, fixed_map, avg_map]
      refine avg_le_avg fun y m => hF _ _ _ ⟨rfl, fun u => (r u).imp_left fun v => ?_⟩
      simp only [hostW, hostM, fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := m
      exact (note_stays ..).2.1 v
    · simp only [onMach, kept, host, fixed, avg_map]
      rw [show ∀ (p : PMF x.Reply) (f : x.Reply → _), (p.bind fun y => PMF.pure (f y)) = p.map f from fun _ _ => rfl, avg_map]
      refine avg_le_avg fun y _ => hF _ _ _ ⟨rfl, fun u => ?_⟩
      have old (v : ω.guess) : τ.1.2.misplaced ∨ ∃ e ∈ tries N τ x ++ L, Hits g e :=
        (r v).imp_right fun ⟨e, m, w⟩ => ⟨e, List.mem_append_right _ m, w⟩
      rcases x with _ | ⟨l, h⟩ | _
      · exact old u
      · simp only [Ledger.note, Bool.or_eq_true, decide_eq_true_eq] at u
        refine u.elim old fun u => or_iff_not_imp_left.2 fun n => ?_
        obtain ⟨e, m, w⟩ := hits_of N n u; exact ⟨e, List.mem_append_left _ m, w⟩
      · exact old u
end MoulinMajority.Linking.Tell
namespace MoulinMajority.ByteBlame.Finding
open Shared.Games Common MoulinMajority.Linking.Tell MoulinMajority.Linking.Guess
theorem guess_rare : Guess := fun G k ok N α B n c => by
  refine ⟨[Linking.Tell.whole k N B], 0, ?_, fun g _ => by simpa using odds_le k N g B⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (lazy_drawn _ _ _).trans_le ((avg_le_avg fun x _ => ?_).trans (avg_const ..).le)
  exact (logged_le one (host_step k N ok.1) _ n ((((.init, { seeds := x }, {}), {}), false), []) (fun _ => none) (c _)
    (.inr fun _ _ u => (u rfl).elim)).trans_eq (zero_add _)
end MoulinMajority.ByteBlame.Finding
