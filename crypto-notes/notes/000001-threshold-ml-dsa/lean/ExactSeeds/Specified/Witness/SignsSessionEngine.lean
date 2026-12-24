import ExactSeeds.Specified.Proof.SeatLayer
import ExactSeeds.Joined.Proof.RelabelTools
/-! # What the engine answers to Join and to a reply, and tools for two hosts with one law -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Witness.Signing.Behind
open Finset Function Classical Common SeedEngine SeedEngine.Setting
open Joined.Proof.Label (leaves_map leaves_all leaves_mono)
open scoped ENNReal
set_option linter.unusedSectionVars false

section Tools
variable {Q α β V W : Type} {R : Q → Type} (L : (x : Q) → V × W → PMF (R x × V × W)) (K : (x : Q) → W → PMF (R x × W))
/-- The program has one law under both hosts. -/
def Equal (p : Prog Q R α) (u : V × W) : Prop :=
  ∀ φ : α → W → ℝ≥0∞, mean (lawWith L p u) (fun r => φ r.1 r.2.2) = mean (lawWith K p u.2) fun r => φ r.1 r.2
variable {L K}
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (l : Leaves P p)
    (k : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := Joined.Proof.Label.leaves_seq.2 (leaves_mono l k)
theorem Equal.pure (a : α) (u) : Equal L K (pure a : Prog Q R α) u := fun φ => by simp only [lawWith_pure, mean_pure]
theorem Equal.bind {p : Prog Q R α} {f : α → Prog Q R β} {u} (h : Equal L K p u)
    (k : ∀ r ∈ (lawWith L p u).support, Equal L K (f r.1) r.2) : Equal L K (p >>= f) u := fun φ => by
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_congr _ fun r hr => k r hr φ]
  exact h fun a w => mean (lawWith K (f a) w) fun r => φ r.1 r.2
theorem Equal.call {c : Q} {u} {k : R c → V} (e : L c u = (K c u.2).map fun r => (r.1, k r.1, r.2)) :
    Equal L K (call c) u := fun φ => by rw [lawWith_call, lawWith_call, e, mean_map]
theorem Equal.all {ok : Q → Prop} (h : ∀ c u, ok c → Equal L K (Common.call c) u) {p : Prog Q R α} (hp : p.Calls (fun c => ¬ ok c) 0) (u) :
    Equal L K p u := by
  induction p generalizing u with
  | ret a => exact .pure a u
  | draw l k ih => intro φ; simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b (hp b) u φ)
  | ask c k ih =>
    have o : ok c := by have := hp.1; by_contra n; simp [n] at this
    exact (h c u o).bind (f := k) fun r _ => ih r.1 ((hp.2 r.1).mono (Nat.sub_le ..)) r.2
/-- One program for each index in turn, where each keeps what is said of the others. -/
theorem Equal.each {I : V × W → Prop} : ∀ (n : ℕ) (f : Fin n → Prog Q R α) (A : Fin n → V × W → Prop) (B : Fin n → α → V × W → Prop),
    (∀ j u, I u → A j u → Equal L K (f j) u ∧ ∀ r ∈ (lawWith L (f j) u).support, I r.2 ∧ B j r.1 r.2 ∧
      ∀ l ≠ j, (A l u → A l r.2) ∧ ∀ a, B l a u → B l a r.2) →
    ∀ u, I u → (∀ j, A j u) → Equal L K (each n f) u ∧ ∀ r ∈ (lawWith L (each n f) u).support, I r.2 ∧ ∀ j, B j (r.1 j) r.2
  | 0, _, _, _, _, u, i, _ => ⟨.pure _ _, fun r hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨i, fun j => j.elim0⟩⟩
  | n + 1, f, A, B, h, u, i, a => by
    obtain ⟨e, s⟩ := h 0 u i (a 0)
    have rest (r) (hr : r ∈ (lawWith L (f 0) u).support) := Equal.each (I := fun v => I v ∧ B 0 r.1 v) n (fun j => f j.succ)
      (fun j => A j.succ) (fun j => B j.succ) (fun j v iv av => by
        obtain ⟨e', s'⟩ := h j.succ v iv.1 av
        exact ⟨e', fun z hz => ⟨⟨(s' z hz).1, ((s' z hz).2.2 0 (Fin.succ_ne_zero j).symm).2 _ iv.2⟩, (s' z hz).2.1,
          fun l ne => (s' z hz).2.2 l.succ fun c => ne (Fin.succ_injective _ c)⟩⟩) r.2 ⟨(s r hr).1, (s r hr).2.1⟩
      fun j => ((s r hr).2.2 j.succ (Fin.succ_ne_zero j)).1 (a _)
    rw [each_succ]
    refine ⟨e.bind fun r hr => (rest r hr).1.bind fun _ _ => .pure _ _, fun z hz => ?_⟩
    obtain ⟨r, hr, hz⟩ := mem_lawWith_seq.1 hz
    obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
    obtain rfl := mem_lawWith_pure.1 hz
    obtain ⟨⟨i', b⟩, b'⟩ := (rest r hr).2 y hy
    exact ⟨i', Fin.cases b b'⟩
end Tools

variable {E : Setting} [E.Chosen] {X : E.Profile}
/-- The message is zero at the places that another party owns. -/
def Zero (P : E.Program) (j : E.H) (m : E.Msg) : Prop := ∀ x i, P.owner x = some i → i ≠ j → m x = 0
theorem owned {P : E.Program} {x i} (h : P.owner x = some i) :
    P.senders x = ∅ ∧ ¬ x.IsBundle ∧ ∀ p, x = .prog p → P.target p = none := by
  cases x
  case prog p =>
    simp only [Program.owner] at h
    refine ⟨?_, nofun, fun p' e => ?_⟩
    · simp only [Program.senders]; split <;> simp_all
    · cases e; simp only [Program.target]; split <;> simp_all
  all_goals first | exact ⟨rfl, nofun, nofun⟩ | cases h
/-- The run has sent the answer, in the view of L. -/
def Sends (L L' : E.Live) (j : E.H) (a : E.Sent) : Prop := a ≠ .stop ∧ L'.req = L.req ∧ L'.view = L.view ∧ Zero L.req.prog j a.msg ∧
  (L.view.len < L.req.prog.last → ∃ m, a = .round m)
theorem send_sends (L : E.Live) (t j y) : Leaves (fun o => Sends L o.2 j o.1) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split
  · have one (z) : Sends L { L with sent := L.message t j y z } j (.round (L.message t j y z)) :=
      ⟨nofun, rfl, rfl, fun x i o ne => by simp [Sent.msg, Live.message, o, ne, (owned o).1], fun _ => ⟨_, rfl⟩⟩
    split <;> exact leaves_then (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun z _ => one z
  · exact ⟨nofun, rfl, rfl, fun _ _ _ _ => rfl, fun c => absurd c ‹_›⟩
theorem put_away {γ : Type} (f : E.H → ℕ → γ) {j i} (n b) (h : i ≠ j) : put f j n b i = f i := update_of_ne h ..
theorem put_here {γ : Type} (f : E.H → ℕ → γ) (j n b) : put f j n b j n = b := by simp [put]
/-- The run has stopped, or it goes on from L. -/
def Went (s : E.Real) (j : E.H) (n : ℕ) (next : E.Live → E.Live → Prop) (r : E.Sent × E.Real) : Prop :=
  (∀ i ≠ j, r.2.runs i = s.runs i) ∧ ((r.1 = .stop ∧ ∀ L, r.2.runs j n ≠ .live L) ∨
    ∃ L L' L'', (s.runs j n = .joining L ∨ s.runs j n = .live L) ∧ next L L' ∧ r.2.runs j n = .live L'' ∧ Sends L' L'' j r.1)
theorem engine_join {s : E.Real} {j n} (h : ∀ L, s.runs j n ≠ .live L) (y v) : Leaves (Went s j n Eq) (engine X (.join j n y v) s) := by
  simp only [engine]
  split
  · rename_i L e
    split
    · exact leaves_then (send_sends ..) fun o k => ⟨fun i ne => put_away _ _ _ ne, .inr ⟨L, L, o.2, .inl e, rfl, put_here .., k⟩⟩
    · exact ⟨fun i ne => put_away _ _ _ ne, .inl ⟨rfl, fun L => by simp [put_here]⟩⟩
  · exact ⟨fun _ _ => rfl, .inl ⟨rfl, h⟩⟩
theorem engine_reply (s : E.Real) (j n e v) : Leaves (Went s j n fun L L' => L'.req = L.req ∧ L'.view.len = L.view.len + 1)
    (engine X (.reply j n e v) s) := by
  simp only [engine]
  split
  · rename_i L el
    have stop : Went s j n (fun L L' => L'.req = L.req ∧ L'.view.len = L.view.len + 1) (.stop, { s with runs := put s.runs j n .stopped }) :=
      ⟨fun i ne => put_away _ _ _ ne, .inl ⟨rfl, fun L => by simp [put_here]⟩⟩
    split
    · refine leaves_then (P := fun o => ∀ w ∈ o, View.len w = L.view.len + 1) ?_ fun o k => ?_
      · unfold advance
        dsimp only
        split
        · exact nofun
        · split
          · exact nofun
          · have any {γ : Type} (p : Prog E.Hash (Hash.Ans E) γ) := leaves_all (P := fun _ => True) (fun _ => trivial) p
            repeat' first | refine leaves_then (any _) fun _ _ => ?_ | (show Leaves _ (ite _ _ _); split)
            all_goals
              intro w hw
              split at hw
              · cases hw
              · cases hw; simp [View.len]
      · cases o with
        | none => exact stop
        | some w => exact leaves_then (send_sends ..) fun o q =>
            ⟨fun i ne => put_away _ _ _ ne, .inr ⟨L, { L with view := w }, o.2, .inr el, ⟨rfl, k w rfl⟩, put_here .., q⟩⟩
    · exact stop
  · rename_i no
    exact ⟨fun _ _ => rfl, .inl ⟨rfl, fun L c => no L c⟩⟩
theorem engine_idle {s : E.Real} {j n} (h : ∀ L, s.runs j n ≠ .live L) (e v) : engine X (.reply j n e v) s = pure (.stop, s) := by
  cases c : s.runs j n <;> first | exact absurd c (h _) | simp only [engine, c]
theorem engine_hash (z : E.Hash) (s : E.Real) (T) :
    lawWith (ro (Hash.law E)) (engine X (.hash z) s) T = (ro (Hash.law E) z T).map fun y => ((y.1, s), y.2) := by
  simp only [engine, lawWith_map, lawWith_call]
theorem engine_start {s : E.Real} {T : Tab (Hash.Ans E)} {j x p rid} (t : T (.name x) = some rid) {r}
    (hr : r ∈ (lawWith (ro (Hash.law E)) (engine X (.start j x p) s) T).support) : (r.1.1 = none ∧ r.1.2.runs = s.runs) ∨
      ∃ (macs : _) (z : _) (n : _) (L : E.Live), r.1.1 = some (rid, macs) ∧ X.parse x = some z ∧ L.req = z ∧ L.view.len = 0 ∧
        r.1.2.runs = put s.runs j n (.joining L) := by
  simp only [engine] at hr
  split at hr
  · obtain rfl := mem_lawWith_pure.1 hr; exact .inl ⟨rfl, rfl⟩
  · split at hr
    · rw [lawWith_seq, lawWith_call, ro_some _ t, PMF.pure_bind] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      exact .inr ⟨_, _, _, _, rfl, ‹_›, rfl, rfl, rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact .inl ⟨rfl, rfl⟩
theorem engine_fix (k) (s : E.Real) : Leaves (fun r => r.2.runs = s.runs) (engine X (.fix k) s) := rfl
theorem engine_draw (i) (s : E.Real) : Leaves (fun r => r.2.runs = s.runs) (engine X (.draw i) s) := by
  simp only [engine]
  split
  exacts [leaves_map.2 fun _ => rfl, rfl]
open SeedEngine.Specified in
theorem layer_round {Y : Hashing E} {K : Streaming Y} {I : Intake E} {C F d g} (n : Notes K) (hI : ∀ P i r e, I.split P i r e = []) (j m e p) :
    let e' := ((n.1.1.runs j m).map fun y => I.fill y.1 j y.2.1 y.2.2 e).getD e
    layer X I C F d g (.run (.reply j m e p)) n = call (R := Call.Ans E) (Call.reply j m e' p) >>= fun a : E.Sent =>
      match n.1.2.runs j m with
      | some t => if t.live ∧ a ≠ .stop then (fun h : E.Dg × E.Coins × E.Tail => (a, (n.1.1.sent j m a,
          n.1.2.move j m true fun t => some { t with stage.now := h.1, len := t.len + 1 }), n.2)) <$>
            call (R := Call.Ans E) (Call.hash (.chain (t.len + 1) t.stage.now e'))
        else pure (a, (n.1.1.sent j m a, n.1.2.move j m true fun _ => none), n.2)
      | none => pure (a, (n.1.1.sent j m a, n.1.2), n.2) := by
  intro e'
  have none : ((n.1.1.runs j m).elim [] fun y => I.split y.1 j y.2.1 e) = [] := by cases n.1.1.runs j m <;> simp [hI]
  have a : intake X I (.reply j m e p) n.1.1 = (fun a => (a, n.1.1.sent j m a)) <$> call (Call.reply j m e' p) := by
    simp only [intake, none]
    rfl
  simp only [layer, a, serve_map, serve_call, watch, Functor.map_map, map_bind]
  refine bind_congr fun b => ?_
  cases n.1.2.runs j m with
  | none => rfl
  | some t =>
    dsimp only
    split
    · simp only [Functor.map_map]
    · rfl
end ExactSeeds.Joined.Specified.Witness.Signing.Behind
