import Ml87.ShortLived.Proof.Plan
import Ml87.ShortLived.Proof.Defer
import Ml87.Common.Tools.Encoding
-- A copy of `ShortLived.Proof.Ahead` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The set values and the challenges drawn at the start

Each slot sets one value, so the values may be drawn at the start. The challenge of a slot is read from `H` at the first 64
bytes of its value. No point of that length is ever set, and a random oracle gives one answer at a point whenever it is
read, so the challenges may be read at the start too. -/
noncomputable section
namespace ShortLived.Plan
open Common Classical Finset Function Steps
open scoped ENNReal
variable {S : Signer} {β : Type}

/-- Values for the slots, as a function on all numbers. -/
def spread [Zero β] (v : Fin S.cap → β) (k : ℕ) : β := if h : k < S.cap then v ⟨k, h⟩ else 0
theorem spread_lt [Zero β] (v : Fin S.cap → β) {k : ℕ} (h : k < S.cap) : spread v k = v ⟨k, h⟩ := dif_pos h
theorem spread_update [Zero β] (v : Fin S.cap → β) (i : Fin S.cap) (b : β) {k : ℕ} (h : k ≠ i) :
    spread (update v i b) k = spread v k := by
  unfold spread; split
  · exact update_of_ne (fun e => h (congrArg Fin.val e)) _ _
  · rfl

/-- A session of the second game with its set value given. -/
def opening (a : Rho × Mat) (k : ℕ) (msg : Bytes) (rg : ZMod 512) (o : S.Off) (g : Setting S) (t : Vec 8 Fq) (out : Out) :
    Prg (Option S.X × Setting S) := do
  let y ← sample S.nonce
  let x := S.form (image a.2 (rotP rg y))
  let mu ← digest (look g.table) (PK.of a t) msg
  let table := update g.table (mu ++ w1Encode (S.point o x)) (some out)
  let c := sampleInBall (← look table (take 64 out))
  pure (some x, ⟨{ g.st with sessions := update g.st.sessions k (some ⟨mu, c, y.1, rg⟩) }, table⟩)
/-- The second game's signer on given set values. -/
def midStep (a : Rho × Mat) (outs : ℕ → Out) : (x : Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .open k msg rg o, g => match g.st.t, g.st.sessions k with
    | some t, none => if k < S.cap then opening a k msg rg o g t (outs k) else pure (none, g)
    | _, _ => pure (none, g)
  | x, g => setStep S a x g

theorem leaves_opening (a : Rho × Mat) (k msg rg o) (g : Setting S) (t out) : Leaves
    (fun r => ∃ e, r.2.st.sessions = update g.st.sessions k (some e)) (opening a k msg rg o g t out) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => ⟨_, rfl⟩
/-- Moves other than the opening of a session keep the sessions and the set points. -/
theorem leaves_setStep (a : Rho × Mat) (x : Move S.X S.Off) (hx : ∀ k msg rg o, x ≠ .open k msg rg o) (g : Setting S) :
    Leaves (fun r => r.2.st.sessions = g.st.sessions ∧ r.2.table = g.table) (setStep S a x g) := by
  obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
  cases x with
  | hash x => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | key r' o => cases t <;> exact ⟨rfl, rfl⟩
  | answer k =>
    simp only [setStep, step]
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | «open» k msg rg o => exact (hx _ _ _ _ rfl).elim
theorem filled_update {ss : ℕ → Option Session} {i k : ℕ} {e : Session} (h : ss i ≠ none) : update ss k (some e) i ≠ none := by
  by_cases c : i = k
  · subst c; simp
  · rwa [update_of_ne c]
theorem leaves_mono {α : Type} {P P' : α → Prop} {p : Prg α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  rw [← bind_pure p]; exact leaves_seq h i

theorem set_same_mid (a : Rho × Mat) {α : Type} (p : Prog (Move S.X S.Off) Move.Reply α) (fin : α × Setting S → Prg Prop)
    (g : Setting S) : (p.serve (setStep S a) g >>= fin).Same
      (sample (each S.cap fun _ => unif Out) >>= fun v => p.serve (midStep a (spread v)) g >>= fin) := by
  have refl : ∀ {β : Type} (q : Prg (β × Setting S)), Along Eq q q := fun q F F' c => Prog.Same.right q fun r => c r.1 r.2 r.2 rfl
  refine ahead_same (Rel := Eq) (full := fun i g => g.st.sessions i ≠ none) _ ?_ ?_ ?_
    (fun a s t e => e ▸ Prog.Same.refl _) p rfl
  · rintro x g _ rfl
    cases x with
    | «open» k msg rg o =>
      obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
      rcases t with _ | t
      · exact .inl ⟨_, fun _ => rfl, refl _⟩
      rcases h : ss k with _ | e
      swap
      · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [midStep, h], by simp only [setStep, h]; exact refl _⟩
      by_cases l : k < S.cap
      swap
      · exact .inl ⟨pure (none, ⟨⟨s, some t, r, ss⟩, tb⟩), fun _ => by simp only [midStep, h, if_neg l],
          by simp only [setStep, h, if_neg l]; exact refl _⟩
      refine .inr ⟨⟨k, l⟩, opening a k msg rg o ⟨⟨s, some t, r, ss⟩, tb⟩ t,
        fun v => by simp only [midStep, h, if_pos l, spread_lt v l], fun b => ?_, ?_⟩
      · exact leaves_mono (leaves_opening _ _ _ _ _ _ _ _) fun r ⟨e, he⟩ => by simp [he]
      · refine Along.of_same ?_ (Prog.Same.refl _) (refl _)
        simp only [setStep, h, if_pos l]
        exact (Prog.Same.right _ fun y => (Prog.Same.sample_comm _ _ _).symm).trans (Prog.Same.sample_swap _ _ _)
    | _ => exact .inl ⟨_, fun _ => rfl, refl _⟩
  · intro i v b x g full
    cases x with
    | «open» k msg rg o =>
      by_cases c : k = i
      · subst c
        obtain ⟨e, h⟩ := Option.ne_none_iff_exists'.1 full
        simp only [midStep, h]
        split <;> simp_all
      · simp only [midStep, spread_update v i b c]
    | _ => rfl
  · intro i v x g full
    cases x with
    | «open» k msg rg o =>
      simp only [midStep]
      split
      · split
        · exact leaves_mono (leaves_opening _ _ _ _ _ _ _ _) fun r ⟨e, he⟩ => by rw [he]; exact filled_update full
        · exact full
      · exact full
    | _ => exact leaves_mono (leaves_setStep a _ (by simp) g) fun r h => by rw [h.1]; exact full

/-! ## Challenges read at the start -/
abbrev Table := Tab fun _ : Bytes => Out
abbrev hash : (z : Bytes) → Table → PMF (Out × Table) := ro fun _ => unif Out
theorem table_keeps {α : Type} (p : Prg α) {T : Table} {z : Bytes} {o : Out} (h : T z = some o) :
    ∀ r ∈ (lawWith hash p T).support, r.2 z = some o := ro_keeps _ p h
theorem hash_some {T : Table} {z : Bytes} {o : Out} (h : T z = some o) : hash z T = .pure (o, T) := ro_some _ h
theorem reads_support : ∀ (n : ℕ) (z : Fin n → Bytes) (T : Table),
    ∀ r ∈ (lawWith hash (each n fun k => sampleInBall <$> (call (z k) : Prg Out)) T).support,
      ∀ k, ∃ o, r.2 (z k) = some o ∧ r.1 k = sampleInBall o
  | 0, _, _, _, _, k => k.elim0
  | n + 1, z, T, r, hr, k => by
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨x', hx', rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    rw [lawWith_call] at hx'
    refine Fin.cases ⟨x'.1, table_keeps _ (ro_holds _ hx') y hy, ?_⟩ (fun j => ?_) k
    · simp only [Fin.cons_zero]
    · simpa only [Fin.cons_succ] using reads_support n (fun i => z i.succ) _ y hy j
theorem leaves_digest (h : Bytes → Prg Out) (pk : PK) (msg : Bytes) : Leaves (·.length = 64) (digest h pk msg) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ => length_take (by norm_num) _
/-- Each set point has the length of `μ ‖ w₁`. -/
def Long (table : Bytes → Option Out) : Prop := ∀ z, table z ≠ none → z.length = 1088
theorem Long.update {table : Bytes → Option Out} (h : Long table) {mu : Bytes} (hm : mu.length = 64) (w v) :
    Long (update table (mu ++ w1Encode w) v) := fun z hz => by
  by_cases c : z = mu ++ w1Encode w
  · rw [c, List.length_append, hm, length_w1Encode]
  · rw [update_of_ne c] at hz; exact h z hz
theorem Long.look {table : Bytes → Option Out} (h : Long table) (out : Out) : look table (take 64 out) = call (take 64 out) := by
  have : table (take 64 out) = none := by
    by_contra c
    have := h _ c
    rw [length_take (by norm_num)] at this; omega
  rw [ShortLived.look, this]; rfl
theorem long_aheadStep (a : Rho × Mat) (outs cs) (x : Move S.X S.Off) (g : Setting S) (h : Long g.table) :
    Leaves (fun r => Long r.2.table) (aheadStep S a outs cs x g) := by
  cases x with
  | «open» k msg rg o =>
    simp only [aheadStep]
    split
    · split
      · exact leaves_seq' _ fun y => leaves_seq (leaves_digest _ _ _) fun mu hm => h.update hm _ _
      · exact h
    · exact h
  | _ => exact leaves_mono (leaves_setStep a _ (by simp) g) fun r e => by rw [e.2]; exact h
theorem ahead_eq_mid (a : Rho × Mat) {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ} (x : Move S.X S.Off) (g : Setting S) (T : Table)
    (h : Long g.table) (hT : ∀ k < S.cap, ∃ o, T (take 64 (outs k)) = some o ∧ cs k = sampleInBall o) :
    lawWith hash (aheadStep S a outs cs x g) T = lawWith hash (midStep a outs x g) T := by
  cases x with
  | «open» k msg rg o =>
    obtain ⟨⟨s, t, r, ss⟩, tb⟩ := g
    rcases t with _ | t
    · rfl
    rcases e : ss k with _ | e'
    swap
    · simp only [aheadStep, midStep, e]
    by_cases l : k < S.cap
    swap
    · simp only [aheadStep, midStep, e, if_neg l]
    obtain ⟨o', ho, hc⟩ := hT k l
    simp only [aheadStep, midStep, e, if_pos l, opening, lawWith_sample_seq]
    refine congrArg _ (funext fun y => ?_)
    rw [lawWith_seq, lawWith_seq]
    refine bind_congr_support _ fun r hr => ?_
    rw [(h.update (lawWith_leaves (leaves_digest _ _ _) _ r hr) _ _).look, lawWith_call_seq,
      hash_some (table_keeps _ ho r hr), PMF.pure_bind, hc]
  | _ => rfl
theorem oddsAt_mid (a : Rho × Mat) {α : Type} (p : Prog (Move S.X S.Off) Move.Reply α) (fin : α × Setting S → Prg Prop)
    (g : Setting S) (h : Long g.table) (v : Fin S.cap → Out) (T : Table) :
    oddsAt (p.serve (midStep a (spread v)) g >>= fin) T =
      oddsAt ((each S.cap fun k => sampleInBall <$> (call (take 64 (v k)) : Prg Out)) >>= fun cs =>
        p.serve (aheadStep S a (spread v) (spread cs)) g >>= fin) T := by
  rw [← oddsAt_unread (each S.cap fun k => sampleInBall <$> (call (take 64 (v k)) : Prg Out)), oddsAt_seq, oddsAt_seq]
  refine mean_congr _ fun r hr => ?_
  have hT : ∀ k < S.cap, ∃ o, r.2 (take 64 (spread v k)) = some o ∧ spread r.1 k = sampleInBall o := fun k l => by
    rw [spread_lt v l, spread_lt r.1 l]; exact reads_support _ _ _ r hr ⟨k, l⟩
  rw [oddsAt_seq, oddsAt_seq, lawWith_serve, lawWith_serve]
  congr 2
  refine (lawWith_congr (Inv := fun u : Setting S × Table => Long u.1.table ∧
    ∀ k < S.cap, ∃ o, u.2 (take 64 (spread v k)) = some o ∧ spread r.1 k = sampleInBall o)
    (fun x u hu => by rw [ahead_eq_mid a x u.1 u.2 hu.1 hu.2]) (fun x u hu w hw => ?_) p ⟨h, hT⟩).symm
  obtain ⟨w', hw', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ⟨lawWith_leaves (long_aheadStep a _ _ x u.1 hu.1) _ w' hw', fun k l => by
    obtain ⟨o, ho, hc⟩ := hu.2 k l; exact ⟨o, table_keeps _ ho w' hw', hc⟩⟩

theorem ahead_any (S : Signer) (𝒜 : Adversary S) : Pr (setGame S 𝒜) = Pr (aheadGame S 𝒜) := by
  rw [pr_eq (setGame S 𝒜), pr_eq (aheadGame S 𝒜)]
  refine congrArg ENNReal.toReal ?_
  unfold setGame aheadGame
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  rw [oddsAt_of_same (set_same_mid a (𝒜 a) _ _), oddsAt_sample]
  unfold ahead
  simp only [LawfulMonad.bind_assoc, pure_bind]
  rw [oddsAt_sample, ← unif_pi]
  exact congrArg _ (funext fun v => oddsAt_mid a (𝒜 a) _ _ (fun _ c => (c rfl).elim) v _)
theorem ahead_step : Ahead := fun S W 𝒜 => ahead_any (exact S W) 𝒜
end ShortLived.Plan
