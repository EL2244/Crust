import ExactSeeds.Robust.Witness.ProgressJoined
import ExactSeeds.Robust.Witness.ProgressTrue
/-! # Control: progress needs online sets of `2f + 1` holders

The written coordinator plays against the holders on points with an online set of fewer than `2f + 1` members. Honest holders refuse the start,
so the coordinator counts an honest holder as late, and the report is unfair on each path of the game. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Engine
namespace Small

section Paths
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ok : (x : Q) → R x → Prop} {ok' : (x : Q') → R' x → Prop} {P : α → Prop}
/-- Each result meets `P` on the paths whose answers meet `ok`. -/
def Sure (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Sure ok P (k b)
  | .ask x k => ∀ r, ok x r → Sure ok P (k r)
theorem Sure.any (p : Prog Q R α) : Sure ok (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact fun r _ => ih r
theorem Sure.bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Sure ok P p) (h' : ∀ a, P a → Sure ok P' (f a)) :
    Sure ok P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r k => ih r (h r k)
theorem Sure.skip {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h' : ∀ a, Sure ok P' (f a)) : Sure ok P' (p >>= f) :=
  (Sure.any p).bind fun a _ => h' a
theorem Sure.map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Sure ok P p) (h' : ∀ a, P a → P' (f a)) : Sure ok P' (f <$> p) :=
  h.bind (f := fun a => pure (f a)) h'
theorem Sure.mono {P' : α → Prop} {p : Prog Q R α} (h : Sure ok P p) (h' : ∀ a, P a → P' a) : Sure ok P' p := by
  induction p with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r k => ih r (h r k)
theorem Sure.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Sure ok' (fun r => ok x r.1) (h x s)) {p : Prog Q R α}
    (c : Sure ok P p) (s : σ) : Sure ok' (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact c
  | draw _ _ ih => exact fun b => ih b (c b) s
  | ask x k ih => exact (hh x s).bind fun r e => ih r.1 (c r.1 e) r.2
theorem Sure.each : ∀ (n : ℕ) (P : Fin n → α → Prop) (f : Fin n → Prog Q R α), (∀ i, Sure ok (P i) (f i)) →
    Sure ok (fun v => ∀ i, P i (v i)) (each n f)
  | 0, _, _, _ => (·.elim0)
  | n + 1, post, f, h => (h 0).bind fun _ a => (Sure.each n (fun i => post i.succ) _ fun i => h i.succ).bind fun _ v =>
      Fin.cases a v
theorem Sure.foldlM {ι : Type} {I : ℕ → α → Prop} (f : α → ι → Prog Q R α) (h : ∀ n a i, I n a → Sure ok (I (n + 1)) (f a i)) :
    ∀ (l : List ι) (n : ℕ) (a : α), I n a → Sure ok (I (n + l.length)) (l.foldlM f a)
  | [], _, _, k => k
  | i :: l, n, a, k => (h n a i k).bind fun b e => by
    have := Sure.foldlM f h l (n + 1) b e
    rwa [Nat.add_right_comm] at this
theorem Sure.lawWith (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} (c : Sure (fun _ _ => True) P p) (s : σ) :
    ∀ y ∈ (lawWith h p s).support, P y.1 := by
  induction p generalizing s with
  | ret a => exact fun y hy => (PMF.mem_support_pure_iff _ _).1 hy ▸ c
  | draw _ _ ih => exact fun y hy => let ⟨b, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; ih b (c b) s y e
  | ask _ _ ih => exact fun y hy => let ⟨r, _, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; ih r.1 (c r.1 trivial) r.2 y e
theorem Sure.law (E : Env Q R) {p : Prog Q R α} (c : Sure (fun _ _ => True) P p) : ((E.law p).toOuterMeasure {y | P y}).toReal = 1 := by
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y hy => ?_, ENNReal.toReal_one]
  obtain ⟨s, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact c.lawWith _ s z hz
end Paths

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ : Type} {R₀ : Q₀ → Type}
/-- A start on fewer than `2f + 1` online holders is refused. -/
def Refuses : (x : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) → Two (Two R₀ Hash.Ans) (fun _ => G.Answer ρ) x → Prop
  | .inr z, y => ∀ i r l, z = .start i r l → #r.O < 2 * Γ.f + 1 → y = .refused
  | .inl _, _ => True
/-- The holders on points answer so in each state. -/
theorem front_refuses {Q : Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (oracle : (z : G.Hash) → Prog Q R z.Ans)
    (hash : Bytes → Prog Q R Out) (pk cap a s hid) (x) (w) :
    Sure (fun _ _ => True) (fun r => Refuses x r.1) (front up oracle hash pk (parties ρ cap oracle hash a s hid) x w) := by
  rcases x with x | x
  · exact Sure.any _
  obtain ⟨m, w⟩ := w
  by_cases k : ∃ i r l, x = .start i r l ∧ #r.O < 2 * Γ.f + 1
  · obtain ⟨i, r, l, rfl, small⟩ := k
    have e : (parties ρ cap oracle hash a s hid).rules (.start i r) w = pure (.refused, w) := by
      show _ <$> (if i ∉ G.corrupt ∧ MayStart w.1 i r then _ else _) = _
      rw [if_neg fun c => absurd c.2.2.1 (not_le.2 small)]
      rfl
    show Sure _ _ (if _ then (parties ρ cap oracle hash a s hid).rules (.start i r) w >>= _ else _)
    rw [e]
    split_ifs <;> exact fun _ _ _ _ _ => rfl
  · exact (Sure.any _).mono fun _ _ i r l e small => absurd ⟨i, r, l, e, small⟩ k

variable (H : Bytes → Out) (E : Rho → Mat) (pk : Online.Key)
/-- The same rule on the calls of the coordinator. The faulty parties may say anything. -/
def Linked : (x : (((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ) →
    Two (Two (Two (World.plain H E).R Hash.Ans) fun _ => G.Answer ρ) (fun _ => G.H → G.Answer ρ) x → Prop
  | .inl z, y => Refuses z y
  | .inr _, _ => True
theorem starts_refused (r : Request Γ) (l : List G.Lay) (small : #r.O < 2 * Γ.f + 1) :
    Sure (Linked H E) (fun o => ∀ j ∉ G.corrupt, o j = .refused) (toAll (G := G) (ρ := ρ) H E r.O (.start · r l)) := by
  refine (Sure.each _ (fun _ y => y = .refused) _ fun j => ?_).bind fun o ho => Sure.skip fun o' j hj => ?_
  · split_ifs
    · exact fun y k => k _ _ _ rfl small
    · rfl
  · exact (if_neg hj).trans (ho j)
/-- An honest holder is late in the report. -/
def Wrongs (y : G.Report) : Prop := ∃ j ∈ y.blame.late, j ∉ G.corrupt
theorem first_round (panel msg n) (m m' : G.Mem ρ) (r : Request Γ) (l g) {o} (ho : ∀ j ∉ G.corrupt, o j = .refused) {j} (hj : j ∈ r.O) (hc : j ∉ G.corrupt) :
    Sure (Linked H E) (fun y => ∃ x ∈ y.1, j ∈ x.2.late) (rounds H E pk panel msg (n + 1) m (m'.first r l g) o (none, fun _ => none)) := by
  have step : (m'.first r l g).step pk.2 = .top := rfl
  have O : (m'.first r l g).O = r.O := rfl
  unfold rounds
  dsimp only
  rw [if_neg fun ⟨_, _, _, e⟩ => by rw [step] at e; cases e]
  simp only [step, O]
  rw [if_pos ⟨j, hj, by rw [ho j hc]⟩]
  exact ⟨_, rfl, mem_filter.2 ⟨hj, by rw [ho j hc]⟩⟩
theorem serve_wrongs (m : G.Mem ρ) (x : G.Job ρ) (small : #x.O < 2 * Γ.f + 1) (honest : ∃ j ∈ x.O, j ∉ G.corrupt) :
    Sure (Linked H E) (fun y => Wrongs y.1) (Engine.serve H E pk m x) := by
  obtain ⟨j, hj, hc⟩ := honest
  unfold Engine.serve
  dsimp only
  refine Sure.skip fun _ => Sure.skip fun _ => Sure.skip fun m' => ?_
  refine Sure.bind (starts_refused H E ⟨x.msg, x.O, _, _, _, _⟩ [x.lay] small) fun o ho => Sure.skip fun g => ?_
  refine Sure.bind (first_round H E pk _ _ (G.levels #x.O .one + 17) _ _ ⟨x.msg, x.O, _, _, _, _⟩ _ g ho hj hc) ?_
  rintro ⟨_, m', v⟩ ⟨y, rfl, late⟩
  exact Sure.skip fun _ => ⟨j, late, hc⟩
/-- There are `runs` reports, and an honest holder is late in each. -/
def AllWrong (runs : ℕ) (l : List G.Report) : Prop := l.length = runs ∧ ∀ y ∈ l, Wrongs y
theorem chair_wrongs (known key) (next : List G.Report → G.Job ρ) (runs : ℕ) (small : ∀ l, #(next l).O < 2 * Γ.f + 1)
    (honest : ∀ l, ∃ j ∈ (next l).O, j ∉ G.corrupt) : Sure (Linked H E) (AllWrong runs) (chair H E pk known key next runs) :=
  Sure.skip fun _ => (Sure.foldlM (I := fun n (s : List G.Report × G.Mem ρ) => AllWrong n s.1) _
    (fun _ s _ k => (serve_wrongs H E pk s.2 _ (small _) (honest _)).map fun _ e => ⟨by simp [k.1], fun y hy =>
      (List.mem_append.1 hy).elim (k.2 y) fun q => List.mem_singleton.1 q ▸ e⟩) _ 0 _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩).map
    fun _ h => by simpa using h
theorem game_wrongs (cap a s known key) (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) (small : ∀ l, #(next l).O < 2 * Γ.f + 1)
    (honest : ∀ l, ∃ j ∈ (next l).O, j ∉ G.corrupt) : Sure (fun _ _ => True) (fun y => AllWrong runs y.1)
      (G.onPoints ρ (.plain H E) cap a s (beside H E A (chair H E (a, image a.2 s) known key next runs))) := by
  have b : Sure Refuses (AllWrong runs) (beside H E A (chair H E (a, image a.2 s) known key next runs)) := by
    refine (Sure.serve ?_ (chair_wrongs H E _ known key next runs small honest) _).map fun _ h => h
    rintro (z | q) w
    · exact fun _ k => k
    · exact Sure.any _
  exact Sure.skip fun hid => (Sure.serve (ok := fun _ _ => True) (fun _ _ => Sure.any _)
    ((Sure.serve (front_refuses _ _ _ _ cap a s hid) b _).map (P' := fun y : Ends ρ (List G.Report) => AllWrong runs y.1) fun _ h => h) _).map
      fun _ h => h
end Small
open Small

/-- The chance of the event that `Progress` bounds: the reports are not `runs` fair reports on their jobs. -/
def unfair (H : Bytes → Out) (E : Rho → Mat) {Γ : Profile} {G : Engine Γ} {ρ : Rule} (cap : ℕ) (a : Rho × Mat) (s : Pair) (known : G.Streams)
    (key : G.H → G.Wires) (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) : ℝ :=
  (((World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E A (chair H E (a, image a.2 s) known key next runs)))).toOuterMeasure
    {y | ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
      y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)}).toReal
/-- Control, played in the game: let each job have fewer than `2f + 1` online holders, with an honest one among them. Then for each engine, hash, key and
program of the faulty parties, the written coordinator gives one report for each attempt and counts an honest holder as late in each, with
chance 1, since honest holders refuse the start. So with one or more attempts a report is unfair with chance 1. -/
theorem small_set_unfair (H : Bytes → Out) (E : Rho → Mat) {Γ : Profile} {G : Engine Γ} {ρ : Rule} (cap a s known key)
    (next : List G.Report → G.Job ρ) (runs : ℕ) (A : G.Cheaters ρ) (small : ∀ l, #(next l).O < 2 * Γ.f + 1)
    (honest : ∀ l, ∃ j ∈ (next l).O, j ∉ G.corrupt) :
    (((World.plain H E).env.law (G.onPoints ρ _ cap a s (beside H E A (chair H E (a, image a.2 s) known key next runs)))).toOuterMeasure
      {y | y.1.length = runs ∧ ∀ x ∈ y.1, ∃ j ∈ x.blame.late, j ∉ G.corrupt}).toReal = 1 ∧
    (0 < runs → unfair H E cap a s known key next runs A = 1) := by
  have g := game_wrongs H E cap a s known key next runs A small honest
  refine ⟨Sure.law _ g, fun some => Sure.law _ (g.mono ?_)⟩
  rintro y h ⟨len, all⟩
  have p : 0 < y.1.length := len ▸ some
  obtain ⟨j, late, hc⟩ := h.2 _ (List.getElem_mem p)
  exact hc ((all 0 p).2.2.1 (mem_union_right _ late))
/-- Control with its contrast: take a valid profile at the design's test slots with `f ≤ 12`, a set of at most `f` faulty holders that stay silent, a
short key, an admitted message and 1 to `2^64` attempts. One engine at the design's sizes and one set of counts with terms below `2^-119` serve each online
set `O`. With `2f + 1` or more members all premises of `Progress` hold, and a report is unfair with chance below `2^-119`. With fewer members and an
honest one among them only the size of `O` has changed, and a report is unfair with chance 1. The second case is played, and the first follows from the claim. -/
theorem needs_online_set (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s : Pair) (msg : Bytes)
    (C : Finset (Fin Γ.N)) (runs : ℕ) (V : Γ.Valid) (slots : Γ.σ = design) (few : Γ.f ≤ 12) (admits : Γ.admits msg)
    (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hC : #C ≤ Γ.f) (some : 0 < runs) (many : runs ≤ 2 ^ 64) :
    ∃ (G : Engine Γ) (n : Counts) (h k : ℕ), G.corrupt = C ∧ G.Sized ∧ G.slack n (h + k * (Γ.N + G.depth + 4)) < 1 / 2 ^ 119 ∧
      ∀ (O : Finset G.H) known key, let next (l : List G.Report) : G.Job ρ := { striking z msg l with O := O }
        Counted (beside H E (silent G ρ) (chair H E (a, image a.2 s) known key next runs)) n h k ∧
        (2 * Γ.f + 1 ≤ #O → G.Able runs s next runs ∧ unfair H E runs a s known key next runs (silent G ρ) < 1 / 2 ^ 119) ∧
        (#O < 2 * Γ.f + 1 → (∃ j ∈ O, j ∉ C) → unfair H E runs a s known key next runs (silent G ρ) = 1) := by
  obtain ⟨G₀, sz, most, -, ⟨-, -, -, seven⟩, cuts, lv, all⟩ := caps_met Γ 1 V slots few (by decide) (by decide)
  have dp : G₀.depth ≤ 64 := by omega
  obtain ⟨plus, fits, serves⟩ := all C hC
  let G : Engine Γ := { G₀ with corrupt := C, plus := plus }
  have N : Γ.N ≤ 37 := by have := V.holders; omega
  obtain ⟨hk, hh, hq⟩ := chair_sizes Γ.N G.depth runs 0 N dp many (by norm_num)
  have sz' : G.Sized := ⟨sz.two, sz.short, sz.long, sz.dg, sz.salt, sz.most⟩
  have cnt (known key next) := chair_counts H E Γ G ρ (a, image a.2 s) known key next runs (silent G ρ) 0 V lv cuts fun _ _ => trivial
  dsimp only at cnt
  generalize (1 + runs * (4 * Γ.N + 48)) * 0 + runs * (2 * Γ.N * G.depth + 38 * Γ.N + 66) = h at cnt hh hq
  generalize 1 + runs * (Γ.N * (4 * Γ.N + 42) + 6) = k at cnt hk hq
  have small := slack_size Γ G ⟨h, h, h, h, k, k, k, k, k, k⟩ (h + k * (Γ.N + G.depth + 4)) V sz'
    ⟨hh, hh, hh, hh, hk, hk.trans (by norm_num), hk, hk, hk, hk⟩ (by positivity) (by exact_mod_cast hq)
  refine ⟨G, _, h, k, rfl, sz', small, fun O known key => ⟨cnt .., fun large => ?_, fun less honest =>
    (small_set_unfair H E _ a s known key _ runs _ (fun _ => less) fun _ => honest).2 some⟩⟩
  have able : G.Able runs s (fun l => ({ striking z msg l with O := O } : G.Job ρ)) runs :=
    ⟨fits, most ▸ one_pos, serves, short, le_rfl, fun _ => ⟨large, admits, fun _ _ => ⟨le_rfl, by positivity⟩⟩⟩
  exact ⟨able, (progress H E Γ G ρ runs a s known key _ runs _ _ _ _ able (cnt ..)).trans_lt small⟩
end ExactSeeds.Robust.Witness
