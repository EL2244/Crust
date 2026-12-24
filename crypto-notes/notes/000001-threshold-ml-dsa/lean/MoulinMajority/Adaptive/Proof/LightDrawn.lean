import MoulinMajority.Adaptive.Proof.LightStill
import MoulinMajority.Adaptive.Proof.LightFall
import MoulinMajority.Adaptive.Proof.LightLaw
/-! # The light simulator: its draws -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
variable {G : Setup} {Q α β : Type} {R : Q → Type} {P P' : AnyDraw → Prop} {T T' : α → ℕ → Prop}

theorem Still.draws {n : ℕ} (h : ∀ y, T y n) : ∀ {p : Prog Q R α}, Still p → DrawsOnly P T p n
  | .ret a, _ => h a
  | .draw .., u => u.elim
  | .ask .., u => fun r => Still.draws h (u r)
theorem draws_mono (e : ∀ d, P d → P' d) (e' : ∀ y m, T y m → T' y m) : ∀ {p : Prog Q R α} {n}, DrawsOnly P T p n → DrawsOnly P' T' p n
  | .ret a, n, u => e' a n u
  | .draw .., _, u => ⟨e _ u.1, fun b => draws_mono e e' (u.2 b)⟩
  | .ask .., _, u => fun r => draws_mono e e' (u r)
theorem draws_and {L : α → Prop} : ∀ {p : Prog Q R α} {n}, DrawsOnly P T p n → Leaves L p → DrawsOnly P (fun y m => L y ∧ T y m) p n
  | .ret _, _, u, l => ⟨l, u⟩
  | .draw .., _, u, l => ⟨u.1, fun b => draws_and (u.2 b) (l b)⟩
  | .ask .., _, u, l => fun r => draws_and (u r) (l r)
theorem draws_bind {T : β → ℕ → Prop} {f : α → Prog Q R β} : ∀ {p : Prog Q R α} {n}, DrawsOnly P (fun a m => DrawsOnly P T (f a) m) p n → DrawsOnly P T (p >>= f) n
  | .ret _, _, u => u
  | .draw .., _, u => ⟨u.1, fun b => draws_bind (u.2 b)⟩
  | .ask .., _, u => fun r => draws_bind (u r)
theorem draws_map {T : β → ℕ → Prop} {f : α → β} {p : Prog Q R α} {n} (h : DrawsOnly P (fun a => T (f a)) p n) : DrawsOnly P T (f <$> p) n :=
  draws_bind (f := fun a => .ret (f a)) h
theorem draws_lowered : ∀ {p : OverIdeal α} {n}, DrawsOnly P T p n → DrawsOnly P T (lowered p) n
  | .ret _, _, u => u
  | .draw .., _, u => ⟨u.1, fun b => draws_lowered (u.2 b)⟩
  | .ask .., _, u => fun r => draws_lowered (u r)

def IsRow (G : Setup) (d : AnyDraw) : Prop := ∃ s : Finset (Party G), d = ⟨_, outside s⟩
theorem draws_draw (j : Party G) (rows : Rows G) (I : SessionId G) (n : ℕ) : DrawsOnly (IsRow G) (fun _ m => m ≤ n + 1) (draw j rows I) n := by
  unfold draw; split
  exacts [Nat.le_succ n, ⟨⟨_, rfl⟩, fun _ => le_rfl⟩]
theorem draws_rows (j : Party G) (l : List (SessionId G)) (rows : Rows G) (n : ℕ) :
    DrawsOnly (IsRow G) (fun _ m => m ≤ n + l.length) (l.foldlM (draw j) rows) n := by
  induction l generalizing rows n with
  | nil => exact le_rfl
  | cons I l ih =>
    exact draws_bind (draws_mono (fun _ => id) (fun r m e => draws_mono (fun _ => id) (fun _ _ u => by simp only [List.length_cons]; omega) (ih r m))
      (draws_draw j rows I n))
/-- The number of draws of a move. -/
def most : Move G → ℕ | .reply .. => 1 | _ => 0
theorem draws_move (x : Move G) (k : Kept G) :
    DrawsOnly (fun d => most x = 1 ∧ d = ⟨_, coinsFor (seatsOf k x)⟩) (fun _ m => m ≤ most x) (move x k) 0 := by
  let _ := Bad.of k.z.fallen
  let F := k.z.fallen
  have still {p : OverIdeal (Ends G x.Reply)} (h : Still p) (e : (k.z.move (Sim.hooksAt F) (modeFor F (seatsOf k x)) x).run k.n =
      standOf k.z id (fun _ => k.z.opened) <$> p) : DrawsOnly (fun d => most x = 1 ∧ d = ⟨_, coinsFor (seatsOf k x)⟩) (fun _ m => m ≤ most x) (move x k) 0 := by
    rw [light_move, e]; exact ((h.map _).map _).draws fun _ => by exact Nat.zero_le _
  have lt (S) := run_host (modeFor F S) k.z k.n
  have online (y : OnlineMove G) : Still (Adaptive.answer Task.plan (modeFor F ∅) (.online y) k.z.w k.z.s k.n) := by
    rw [run_online, (mode_parts F ∅).2.2.2.2]; exact (calm_answer F y k.z.s k.n).map _
  rcases x with ⟨j, t⟩ | ⟨c, r, p⟩ | c | _ | (y | ⟨c, r, p⟩ | ⟨c, ts, msg⟩ | _)
  · refine still ?_ (run_start _ _ k.z _ j t)
    unfold begin
    refine calm_then (by rw [(mode_parts F _).2.2.2.1]; exact calm_pure _) (fun b s => ?_) k.n
    split
    · rw [settle_mode]; exact calm_wsettle F _ _ _ _ s
    · exact calm_pure _
  · let p' := k.z.names c p
    let S := seatsOf k (.reply c r p)
    have go (h : Still (Adaptive.answer Task.plan (modeFor F S) (.reply c r p') k.z.w k.z.s k.n)) := still h (lt S (.reply c r p'))
    cases ha : k.z.w.runs[c]? with
    | none => exact go (by rw [reply_none _ ha]; exact True.intro)
    | some a =>
      cases e : took k.z.w r p' a with
      | none => exact go (by rw [reply_idle _ ha e]; exact True.intro)
      | some y =>
        by_cases q : Wrong k.z.w c r a
        · exact go (by rw [reply_wrong _ ha e q]; exact True.intro)
        cases y with
        | inl y => exact go (by rw [reply_ends _ ha e q]; exact True.intro)
        | inr κ =>
          obtain ⟨I, u⟩ : ∃ I, Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I :=
            Option.isSome_iff_exists.1 (by simp [Transcript.sid])
          have e₂ := reply_goes (modeFor F S) ha e q u
          by_cases m : (k.z.w.tables.lookup I).isSome
          · exact go (by rw [e₂, if_pos m, rest_mode]; exact calm_rest F _ _ _ _ _ _ _ _)
          rw [light_move]
          refine Eq.mpr (congrArg (DrawsOnly _ _ · 0) (congrArg _ (lt S (.reply c r p')))) (draws_map (draws_map ?_))
          rw [e₂, if_neg m]
          simp only [rest_mode]
          refine Eq.mpr (congrArg (DrawsOnly _ _ · 0) (run_table (coinsFor S) _ k.z.s k.n)) ⟨⟨rfl, rfl⟩, fun ω => ?_⟩
          exact Still.draws (fun _ => by exact le_rfl) (calm_rest F c r p' a κ _ _ _)
  · refine still ?_ (lt ∅ (.abort c))
    simp only [Adaptive.answer]
    cases k.z.w.runs[c]? <;> exact True.intro
  · exact still (by exact True.intro) (lt ∅ .look)
  · exact still (online _) (lt ∅ (.online (.ora y)))
  · exact still (online _) (lt ∅ (.online (.next c r p)))
  · rw [light_move]
    refine Eq.mpr (congrArg (DrawsOnly _ _ · 0) (congrArg _ (run_sign _ _ k.z _ c ts msg))) ?_
    exact ((((calm_open F c ts msg k.z.s k.n).map _).map _).map _).draws fun _ => by exact le_rfl
  · exact still (online _) (lt ∅ (.online .look))

theorem each_mem : ∀ {n : ℕ} {p : Fin n → PMF α} {v}, v ∈ (each n p).support → ∀ i, v i ∈ (p i).support
  | n + 1, p, v, h, i => by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (fun i => each_mem hu i) i
theorem eachOf_off [Zero α] {s : Finset (Party G)} {p : Party G → PMF α} {v} (h : v ∈ (eachOf s p).support) {j} (m : j ∉ s) : v j = 0 := by
  have := each_mem h j
  rw [if_neg m] at this
  exact (PMF.mem_support_pure_iff ..).1 this
theorem pairs_off {s : Finset (Party G)} {T} (h : T ∈ (pairStreams s).support) {a b} (m : ¬ (a ∈ s ∧ b ∈ s)) : T a b = 0 := by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact dif_neg m
theorem narrow {s : Finset (Party G)} (h : #s ≤ 256) : InSession G ⟨_, coinsFor s⟩ := ⟨s, h, rfl⟩
theorem coins_off (s : Finset (Party G)) : ∀ ω ∈ (coinsFor s).support,
    (∀ a b, ¬ (a ∈ s ∧ b ∈ s) → ω.T a b = 0 ∧ ω.π a b = 0) ∧ ∀ j ∉ s, ω.dith j = 0 ∧ ω.wide j = 0 ∧ ω.R j = 0 := by
  intro ω m
  obtain ⟨_, h₁, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, h₂, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, h₃, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, h₄, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, h₆, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact ⟨fun a b e => ⟨pairs_off h₁ e, pairs_off h₄ e⟩, fun j e => ⟨eachOf_off h₂ e, eachOf_off h₃ e, eachOf_off h₆ e⟩⟩
theorem not_narrow (h : 256 < G.n) : ¬ InSession G ⟨_, coinLaw G⟩ := by
  rintro ⟨s, hs, e⟩
  have u := coins_off s
  rw [← show coinLaw G = coinsFor s from eq_of_heq (Sigma.mk.inj e).2] at u
  obtain ⟨a, -, ha⟩ : ∃ a ∈ (univ : Finset (Party G)), a ∉ s := exists_mem_notMem_of_card_lt_card (by simpa using hs.trans_lt h)
  have all (T : Table G) : ∃ ω ∈ (coinLaw G).support, ω.T = T := by
    have step {γ : Type} (q : PMF γ) (f : γ → PMF (Coins G)) (k : ∀ x, ∃ ω ∈ (f x).support, ω.T = T) : ∃ ω ∈ (q.bind f).support, ω.T = T :=
      let ⟨x, hx⟩ := q.support_nonempty; let ⟨ω, m, e⟩ := k x; ⟨ω, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, m⟩, e⟩
    obtain ⟨ω, m, e⟩ := step _ _ fun x₂ => step _ _ fun x₃ => step (unif (Table G)) _ fun x₄ => step (unif (Fin 2960 → Twin)) _ fun x₅ =>
      step _ (fun x₆ => PMF.pure (⟨T, x₂, x₃, x₄, x₅, x₆⟩ : Coins G)) fun x₆ => ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
    exact ⟨ω, (PMF.mem_support_bind_iff ..).2 ⟨T, PMF.mem_support_uniformOfFintype _, m⟩, e⟩
  obtain ⟨ω, m, e⟩ := all fun _ _ _ _ => 1
  have := congrFun₂ (((u ω m).1 a a fun x => ha x.1).1) .online 0
  rw [e] at this
  exact one_ne_zero (congrArg Prod.snd this)

theorem move_inv (hG : G.Fit) {k : Kept G} (i : Inv k) (x : Move G) (hx : ∀ c, x ≠ .abort c) : Leaves (Inv ·.2) (move x k) := by
  rcases move_cases hG i x hx with ⟨-, l⟩ | ⟨I, -, rest, -, e, -, -, l⟩
  · exact leaves_mono (fun _ h => h.1) l
  · rw [e]; exact fun ω => leaves_mono (fun _ h => h.1) (l ω)
theorem answer_draws (hG : G.Fit) (few : ∀ t : Task G, t.Ok → #(seats t) ≤ 256) (x : Act G) (k : Kept G) (i : Inv k) :
    DrawsOnly x.mayDraw (fun y n => Inv y.2 ∧ n ≤ x.draws y.1) (answer x k) 0 := by
  have go (x : Move G) (hx : ∀ c, x ≠ .abort c) := draws_and (draws_move x k) (move_inv hG i x hx)
  have none (x : Move G) (hx : ∀ c, x ≠ .abort c) (e : most x = 0) (P : AnyDraw → Prop) : DrawsOnly P (fun y n => Inv y.2 ∧ n ≤ 0) (move x k) 0 :=
    draws_mono (fun _ u => by have := u.1; omega) (fun _ _ u => e ▸ u) (go x hx)
  rcases x with (⟨j, t⟩ | ⟨c, r, p⟩ | c | _ | y) | j
  case move.reply =>
    refine draws_mono (fun d e => ?_) (fun _ _ => id) (go (.reply c r p) fun _ h => by cases h)
    rw [e.2]
    refine narrow ?_
    simp only [seatsOf]
    cases e : k.z.w.runs[c]? with
    | none => exact Nat.zero_le _
    | some a => exact few _ (Sane.runs i c a e).ok
  case move.abort =>
    obtain ⟨k', st, ⟨e, -⟩ | ⟨I, p, F, -, -, e, -, -, shape⟩⟩ := abort_cases i c
    · rw [e]; exact ⟨st.1, le_rfl⟩
    · rw [e]
      refine draws_map (draws_mono (fun _ => id) (fun r m u => ⟨st.1, ?_⟩) (draws_draw p k.rows I 0))
      obtain ⟨a, b, v⟩ := shape r.table
      simp only [v]
      exact u
  case fall =>
    show DrawsOnly _ _ (ite _ _ _) 0
    split
    · let k' := k.patches k.z.fallen j (List.range k.z.w.committed.length)
      have st : Stays k (keys k.z.w) k' := (patches_full (U := fun _ => ⟨0, 0, 0, 0, 0, 0⟩) hG _ _ i).2
      refine draws_bind (draws_mono (fun _ => id) (fun r m u => ⟨fell_inv (k := k') (rows := r) st.1, u.trans (le_of_eq ?_)⟩) (draws_rows j _ k.rows 0))
      simp only [Act.draws, Stand.history, fill, List.filter_map, List.length_map, zero_add]
      rfl
    · exact ⟨i, le_rfl⟩
  case move.start => exact none (.start j t) (fun _ h => by cases h) rfl _
  case move.look => exact none .look (fun _ h => by cases h) rfl _
  case move.online => exact none (.online y) (fun _ h => by cases h) rfl _
end MoulinMajority.Adaptive.Light
