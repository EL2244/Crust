import Sylvanite.Proof.Impl.Ind.ShippedModel
import Sylvanite.Proof.Math.Ind.HolderStops
import Sylvanite.Proof.Math.Ind.Core
/-! The model of the library's client keeps its limit on failed sessions. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Function Impl Impl.Tok Tok Holder holder
variable {g : Config} {shows : Bool} {sh : sylvanite_core.scheme.Shape} {Q : Type} {R : Q → Type} {M : Model Q R}
  {Leak α : Type} {short : Bytes → Comp Q R (Option Bytes)}

/-- A program that does not call Finalize uses up nothing. -/
theorem pays_idle {c : Env M Leak α} (h : Calls c Cli.wFinish 0) {r} {Φ : α → ℕ → Prop} (p : ∀ a, Φ a r) :
    Pays c r Φ := fun β f k => by
  induction c with
  | pure a => exact k a r (p a)
  | sample _ _ ih => exact fun x => ih x (cost_inv h x)
  | query q _ ih =>
    obtain ⟨a, d⟩ := cost_inv h
    rcases q with q | l | _ | _
    iterate 3 exact fun x => ih x (d x)
    simp [Cli.wFinish] at a

def ends : Core Unit → ℕ | .finish .. => 1 | _ => 0

theorem idle_turn {c : Sim M Unit Leak α} (h : Calls c ends 0) (i xs z) : Calls (wrap (turn i xs) c z) Cli.wFinish 0 :=
  Calls.wrap (fun q _ => by
    cases q
    exacts [(Calls.call ..).map _, (Calls.call ..).map _, (Calls.call ..).map _, Calls.pure ..]) h z

theorem idle_key (i l j) : Calls (Holder.simKey (M := M) (D := Unit) (Leak := Leak) i l j) ends 0 := by
  cases i <;> simp only [Holder.simKey] <;> (repeat' split) <;>
    first | exact Calls.pure .. | exact (Calls.call ..).map _

theorem pays_ite {σ} {k : ∀ q : Core Unit, σ → Env M Leak (q.Ans Leak × σ)} {c : Prop} {dc : Decidable c}
    {a b : Sim M Unit Leak α} {z r Φ} (x : c → Pays (wrap k a z) r Φ) (y : ¬ c → Pays (wrap k b z) r Φ) :
    Pays (wrap k (@ite _ c dc a b) z) r Φ := by
  split_ifs with h
  exacts [x h, y h]

/-- The simulator's object agrees with the ideal client. -/
structure Matched (d : Ideal g) (v : ℕ) (k : Link) (x : Seat) : Prop where
  due : k.due ≤ x.spent
  job : ∀ c, (x.phase c).isSent → ∃ r t, d.job c = .sent v r t

section
variable {d : Ideal g} {v : ℕ} {k : Link} (e : Host) (p q : Bool) (c : Call)

theorem act_period : (d.act v k e p q c).period = d.period := by
  cases c <;> simp only [Ideal.act] <;> (repeat' split) <;> rfl

theorem stops_link {w} (h : w ≠ v) : (d.act v k e p q c).link w = d.link w := by
  cases c <;> simp only [Ideal.act] <;> (repeat' split) <;> simp [h]

theorem act_no (l : d.link v = some (some k)) {k'} (h : (d.act v k e p q c).link v = some (some k')) : k'.no = k.no := by
  revert h
  cases c <;> simp only [Ideal.act] <;> (repeat' split) <;> simp only [update_self, l, Option.some.injEq] <;>
    rintro rfl <;> rfl

theorem stops_job {w j r t} (h : w ≠ v) (a : d.job j = .sent w r t) : (d.act v k e p q c).job j = .sent w r t := by
  cases c <;> simp only [Ideal.act]
  case Validate | Load => exact a
  case Blind c _ _ _ => by_cases z : j = c.val <;> simp [z, a]; subst z; simp [a]
  case Cancel c => by_cases z : j = c.val <;> simp [z, a]; subst z; simp [a, Stage.close, h]
  case Finalize c _ _ =>
    by_cases z : j = c.val
    · subst z
      split
      · rename_i y _; cases a.symm.trans y; rw [if_pos h]; exact a
      · simp [a]
    · (repeat' split) <;> simp [z, a]
end

/-- After a call the object agrees again, and the count has risen by `up`. -/
def Paid (d : Ideal g) (v : ℕ) (k : Link) (e : Host) (c : Call) (p : Bool × Bool) (y : Seat) (up : ℕ) : Prop :=
  (∀ k', (d.act v k e p.1 p.2 c).link v = some (some k') → Matched (d.act v k e p.1 p.2 c) v k' y) ∧
    (d.act v k e p.1 p.2 c).count.val = d.count.val + up

section
variable {d : Ideal g} {v : ℕ} {k : Link} {e : Host} {x y : Seat} (a : Matched d v k x)
include a

theorem due_le (s : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent) :
    (if e.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k).due ≤ y.spent := by
  have := a.due
  split_ifs at s ⊢
  exacts [s, by omega]

theorem post_cancel {c p} (s : y.spent = x.spent) (m : ∀ n, (y.phase n).isSent → n ≠ c.val ∧ (x.phase n).isSent) :
    Paid d v k e (.Cancel c) p y 0 := ⟨fun k' w => by
  simp only [Ideal.act, update_self, Option.some.injEq] at w ⊢
  subst w
  exact ⟨s ▸ a.due, fun n o => by simpa [(m n o).1] using a.job n (m n o).2⟩, rfl⟩

theorem post_blind {c t xs now p} (u : ¬ Barred d.job v (.Blind c t xs now))
    (s : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent)
    (m : ∀ n, (y.phase n).isSent → (x.phase n).isSent ∨ n = c.val ∧ p = (true, true)) :
    Paid d v k e (.Blind c t xs now) p y 0 := ⟨fun k' w => by
  simp only [Ideal.act, update_self, Option.some.injEq] at w ⊢
  subst w
  refine ⟨due_le a s, fun n o => ?_⟩
  by_cases w : n = c.val
  · subst w
    simp only [update_self]
    rcases m _ o with o | ⟨-, rfl⟩
    · obtain ⟨_, _, o⟩ := a.job _ o; rw [o]; exact ⟨_, _, rfl⟩
    · simp only [Barred] at u
      revert u
      rcases d.job c.val with _ | ⟨w, _, _⟩ | _ | _ <;> intro u
      · exact ⟨_, _, rfl⟩
      · cases not_not.1 u; exact ⟨_, _, rfl⟩
      all_goals exact (u trivial).elim
  · simpa [w] using a.job n ((m n o).resolve_right fun o => w o.1), rfl⟩

theorem post_idle {c resp now} (s : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent)
    (m : y.phase = x.phase) : Paid d v k e (.Finalize c resp now) (false, false) y 0 := by
  simp only [Paid, Ideal.act]
  split
  · rename_i w; simp at w
  · refine ⟨fun k' w => ?_, rfl⟩
    simp only [update_self, Option.some.injEq] at w
    subst w
    exact ⟨due_le a s, fun n o => by simpa using a.job n (m ▸ o)⟩

theorem post_check {c resp now q up} {y' : Seat} (s : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent)
    (rd : e.read = true) (sent : (x.phase c.val).isSent) (room : d.count.val < g.limit.val) (lt : y.spent < g.burst.val)
    (hu : up = (e.first.wrote && !(e.first.saved && q && e.second.wrote)).toNat) (s' : y.spent + up ≤ y'.spent)
    (m : ∀ n, (y'.phase n).isSent → (x.phase n).isSent ∧ (n = c.val → e.first.saved = false)) :
    Paid d v k e (.Finalize c resp now) (true, q) y' up := by
  obtain ⟨r', t', jb⟩ := a.job c.val sent
  have due := due_le a s
  simp only [Paid, Ideal.act]
  split
  · rename_i w _
    cases jb.symm.trans w
    rw [if_neg (by simp)]
    refine ⟨fun k' w => ?_, by rw [hu]⟩
    simp only [update_self, Option.some.injEq] at w
    subst w
    refine ⟨by rw [← hu]; dsimp only; omega, fun n o => ?_⟩
    by_cases z : n = c.val
    · simp [z, (m n o).2 z]
    · simpa [z] using a.job n (m n o).1
  · rename_i w
    have t : (true && e.read && decide (d.count.val < g.limit.val) && decide ((if e.read && decide (k.era < d.period) then
        { k with era := d.period, due := 0 } else k).due < g.burst.val)) = true := by
      rw [decide_eq_true room, decide_eq_true (due.trans_lt lt), rd]; rfl
    exact (w _ _ _ jb t).elim
end

theorem pays_serve (c e) {d : Ideal g} {v k} (x : Seat) (j i xs z) {r} (l : d.link v = some (some k))
    (a : Matched d v k x) (u : ¬ Barred d.job v c) (h : g.limit.val - d.count.val ≤ r) :
    Pays (wrap (turn i xs) (serve (M := M) (Leak := Leak) g sh short c e (d.see k c) x j) z) r fun y r' =>
      ∃ up, Paid d v k e c y.1.2.1 y.1.2.2.1 up ∧ g.limit.val - (d.count.val + up) + r ≤ r' + (g.limit.val - d.count.val) := by
  have free : ∀ {up}, g.limit.val - (d.count.val + up) + r ≤ r + (g.limit.val - d.count.val) := by intros; omega
  have key : ∀ (n : Holder.In) (q : Comp Q R (List Bytes)) (Φ : (Shown × (Bool × Bool) × Seat × ℕ) × ℕ × List Bytes → ℕ → Prop),
      (∀ o y (s : Bool) z, Φ ((o, y, { x with loaded := s }, j), z) r) → Pays (wrap (turn i xs)
      (if x.loaded then pure ((0, some (.ok [])), (false, false), x, j) else
        Holder.simKey (M := M) (D := Unit) (Leak := Leak) n (true, false) j >>= fun w =>
        if w.2.1.2 then (fun y => ((0, some (.ok y)), (false, false), { x with loaded := true }, j)) <$> alone (hon q)
        else pure ((0, some (.error .Key)), (false, false), x, j)) z) r Φ := fun n q Φ f => by
    refine pays_ite (fun _ => .pure (f _ _ x.loaded _)) fun _ => ?_
    rw [wrap_bind]
    refine fun β F hF => pays_idle (idle_turn (idle_key ..) ..) (Φ := fun _ k => k = r) (fun _ => rfl) β _ ?_ |> (by
      rw [bind_assoc]; exact ·)
    rintro w _ rfl
    refine (pays_ite (fun _ => ?_) fun _ => ?_) β F hF
    · rw [wrap_map]
      exact .map (pays_idle (idle_turn (Calls.alone ..) ..) fun _ => f _ _ true _)
    · exact .pure (f _ _ x.loaded _)
  cases c <;> simp only [serve]
  case Validate =>
    exact key _ _ _ fun _ _ _ _ => ⟨0, ⟨fun k' m => by cases l.symm.trans m; exact ⟨a.1, a.2⟩, rfl⟩, free⟩
  case Load =>
    exact pays_ite (fun _ => .pure ⟨0, ⟨fun k' m => by cases l.symm.trans m; exact a, rfl⟩, free⟩) fun _ =>
      key _ _ _ fun _ _ _ _ => ⟨0, ⟨fun k' m => by cases l.symm.trans m; exact ⟨a.1, a.2⟩, rfl⟩, free⟩
  case Cancel c =>
    refine pays_ite (fun w => .pure ⟨0, post_cancel a rfl fun n o => ⟨?_, o⟩, free⟩) fun _ =>
      .pure ⟨0, post_cancel (y := { x with phase := update x.phase c.val .over }) a rfl fun n o => ?_, free⟩
    · rintro rfl; simp [o] at w
    · by_cases w : n = c.val
      · simp [w, Phase.isSent] at o
      · exact ⟨w, by simpa [w] using o⟩
  case Blind c t xs' now =>
    refine pays_ite (fun w => .pure ⟨0, post_blind a u (by dsimp only; split <;> omega) fun _ => .inl, free⟩) fun w => ?_
    have rd : e.read = true := by simpa using w
    generalize hy : (if (d.see k (.Blind c t xs' now)).new = true then ({ x with spent := 0 } : Seat) else x) = y
    have y1 : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent := by
      subst hy; by_cases o : k.era < d.period <;> simp [rd, Ideal.see, o]
    have y2 : y.phase = x.phase := by subst hy; split <;> rfl
    iterate 3 refine pays_ite (fun _ => .pure ⟨0, post_blind a u y1 fun _ o => .inl (y2 ▸ o), free⟩) fun _ => ?_
    have m : ∀ (s : Phase Unit) (q : Bool), (s.isSent → q = true) →
        Paid d v k e (.Blind c t xs' now) (true, q) { y with phase := update y.phase c.val s } 0 := fun s q o =>
      post_blind a u y1 fun n w => by
        by_cases z : n = c.val
        · exact .inr ⟨z, by rw [o (by simpa [z] using w)]⟩
        · exact .inl (by simpa [z, y2] using w)
    cases e.coins <;> simp only [Holder.simJob, wrap_map, wrap_call, turn, Bool.false_eq_true, if_false, if_true]
    · exact .pure ⟨0, m .over _ nofun, free⟩
    · refine .map (.map (.map (.start fun o => ⟨0, m _ _ ?_, free⟩)))
      cases o.2 <;> simp [Phase.isSent]
  case Finalize c resp now =>
    refine pays_ite (fun w => .pure ⟨0, post_idle a (by dsimp only; split <;> omega) rfl, free⟩) fun w => ?_
    have rd : e.read = true := by simpa using w
    generalize hy : (if (d.see k (.Finalize c resp now)).new = true then ({ x with spent := 0 } : Seat) else x) = y
    have y1 : (if e.read && decide (k.era < d.period) then 0 else x.spent) ≤ y.spent := by
      subst hy; by_cases o : k.era < d.period <;> simp [rd, Ideal.see, o]
    have y2 : y.phase = x.phase := by subst hy; split <;> rfl
    refine pays_ite (fun _ => .pure ⟨0, post_idle a y1 y2, free⟩) fun h1 =>
      pays_ite (fun _ => .pure ⟨0, post_idle a y1 y2, free⟩) fun h2 => ?_
    have sent : (x.phase c.val).isSent := by simpa [y2] using h1
    have room : d.count.val < g.limit.val := by simpa [Ideal.see] using (not_or.1 h2).1
    have lt := not_le.1 (not_or.1 h2).2
    refine pays_ite (fun w => .pure ⟨_, post_check (y' := { y with spent := y.spent + 1 }) a y1 rd sent room lt rfl
      (Nat.add_le_add_left (Bool.toNat_le _) _) fun n o => ⟨y2 ▸ o, fun _ => by simpa using w⟩, free⟩) fun w => ?_
    have sv : e.first.saved = true := by simpa using w
    have m : ∀ n, (update y.phase c.val .over n).isSent → (x.phase n).isSent ∧ (n = c.val → e.first.saved = false) :=
      fun n o => by
        by_cases z : n = c.val
        · simp [z, Phase.isSent] at o
        · exact ⟨by simpa [z, y2] using o, fun o => (z o).elim⟩
    rcases p : y.phase c.val with _ | ⟨_, _, _⟩ | _ | _ <;> simp only [p, Phase.isSent] at h1 <;> try exact (h1 rfl).elim
    simp only [Holder.simJob, wrap_map, wrap_call, turn]
    refine .map (.map (.map (.finish (by omega) ?_)))
    rintro ⟨lk, _ | o⟩
    · exact ⟨1, post_check (q := false) (y' := { y with phase := update y.phase c.val .over, spent := y.spent + 1 })
        a y1 rd sent room lt (by simp [Write.wrote, sv]) le_rfl m, by split_ifs <;> omega⟩
    · refine ⟨_, post_check (q := true) (y' := { y with
          phase := update y.phase c.val .over, spent := if true && e.second.saved then y.spent else y.spent + 1 })
        a y1 rd sent room lt rfl (by cases s : e.second.saved <;> simp [Write.wrote, sv, s, Bool.toNat_le]) m, ?_⟩
      simp only [Option.isSome, or_true, if_true]; exact free

/-- The periods after `p` among the `W` from `w`. -/
def left (w W p : ℕ) : ℕ := w + W - max w (p + 1)

def InRange (len w W : ℕ) (i : In) : Prop := ∀ t, i = .clock t → w ≤ t.val / len ∧ t.val / len < w + W

/-- What a client can still lose. -/
def loss (w W : ℕ) (d : Ideal g) : ℕ := g.limit.val - d.count.val + g.limit.val * left w W d.period

structure Covered (u w W r : ℕ) (d : ℕ → Ideal g) (z : ℕ) (x : ℕ → Seat) : Prop where
  blank : ∀ k, z ≤ k → ∀ c, ((x k).phase c).isSent = false
  lt : ∀ n v k, (d n).link v = some (some k) → k.no < z
  inj : ∀ n v k n' v' k', (d n).link v = some (some k) → (d n').link v' = some (some k') → k.no = k'.no → n = n' ∧ v = v'
  agree : ∀ n v k, (d n).link v = some (some k) → Matched (d n) v k (x k.no)
  sum : ∑ n ∈ Finset.range u, loss w W (d n) ≤ r

theorem sum_update {u w W r k n} {d : ℕ → Ideal g} (b : ∑ n ∈ Finset.range u, loss w W (d n) ≤ r) (hn : n < u) {y}
    (p : loss w W y + r ≤ k + loss w W (d n)) : ∑ m ∈ Finset.range u, loss w W (update d n y m) ≤ k := by
  replace hn := Finset.mem_range.2 hn
  rw [← Finset.add_sum_erase _ _ hn] at b ⊢
  rw [update_self, Finset.sum_congr rfl fun m x => by rw [update_of_ne (Finset.mem_erase.1 x).1]]
  omega

/-- `Covered` survives a change that opens nothing, keeps the jobs of the objects that stay open and does not raise the
loss. -/
theorem Covered.less {u w W r d z x} (c : Covered (g := g) u w W r d z x) (n) {y : Ideal g}
    (a : ∀ v k, y.link v = some (some k) → (d n).link v = some (some k) ∧
      ∀ j r t, (d n).job j = .sent v r t → y.job j = .sent v r t)
    (p : n < u → loss w W y ≤ loss w W (d n)) : Covered u w W r (update d n y) z x := by
  have l : ∀ m v k, (update d n y m).link v = some (some k) → (d m).link v = some (some k) := fun m v k h => by
    by_cases e : m = n
    · subst e; rw [update_self] at h; exact (a v k h).1
    · rwa [update_of_ne e] at h
  refine ⟨c.blank, fun m v k h => c.lt m v k (l _ _ _ h), fun m v k m' v' k' h h' => c.inj _ _ _ _ _ _ (l _ _ _ h) (l _ _ _ h'),
    fun m v k h => ?_, ?_⟩
  · have := c.agree m v k (l _ _ _ h)
    by_cases e : m = n
    · subst e; rw [update_self] at h ⊢
      exact ⟨this.1, fun j o => (this.2 j o).imp fun _ => .imp fun _ => (a v k h).2 j _ _⟩
    · rwa [update_of_ne e]
  · by_cases hn : n < u
    · exact sum_update c.sum hn (by have := p hn; omega)
    · refine le_trans (Finset.sum_congr rfl fun m h => ?_).le c.sum
      rw [update_of_ne (by rintro rfl; exact hn (Finset.mem_range.1 h))]

theorem Covered.opened {u w W r d z x} (c : Covered (g := g) u w W r d z x) {n} (hn : n < u) (v ref) :
    Covered u w W r (update d n { d n with link := update (d n).link v (some (some ⟨z, ref, (d n).period, 0⟩)) }) (z + 1) x := by
  have l : ∀ m v' k, (update d n { d n with link := update (d n).link v (some (some ⟨z, ref, (d n).period, 0⟩)) } m).link v' =
      some (some k) → (d m).link v' = some (some k) ∨ m = n ∧ v' = v ∧ k.no = z ∧ k.due = 0 := fun m v' k h => by
    by_cases e : m = n
    · subst e; rw [update_self] at h
      by_cases f : v' = v
      · subst f; simp only [update_self, Option.some.injEq] at h; subst h; exact .inr ⟨rfl, rfl, rfl, rfl⟩
      · exact .inl (by simpa [f] using h)
    · rw [update_of_ne e] at h; exact .inl h
  refine ⟨fun k h => c.blank k (by omega), fun m v k h => ?_, fun m v k m' v' k' h h' e => ?_, fun m v k h => ?_,
    sum_update c.sum hn (add_comm ..).le⟩
  · rcases l _ _ _ h with h | h
    · exact (c.lt _ _ _ h).trans (Nat.lt_succ_self _)
    · omega
  · rcases l _ _ _ h with h | h <;> rcases l _ _ _ h' with h' | h'
    · exact c.inj _ _ _ _ _ _ h h' e
    · have := c.lt _ _ _ h; omega
    · have := c.lt _ _ _ h'; omega
    · exact ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm⟩
  · rcases l _ _ _ h with h | h
    · have := c.agree _ _ _ h
      refine ⟨this.1, fun j o => ?_⟩
      by_cases e : m = n
      · subst e; rw [update_self]; exact this.2 j o
      · rw [update_of_ne e]; exact this.2 j o
    · exact ⟨h.2.2.2 ▸ Nat.zero_le _, fun j o => by rw [h.2.2.1, c.blank z le_rfl] at o; cases o⟩

theorem Covered.acted {u w W r r' d z x} (c : Covered (g := g) u w W r d z x) {n} (hn : n < u) {v k e p q o y}
    (h : (d n).link v = some (some k))
    (a : ∀ k', ((d n).act v k e p q o).link v = some (some k') → Matched ((d n).act v k e p q o) v k' y)
    (b : g.limit.val - ((d n).act v k e p q o).count.val + r ≤ r' + (g.limit.val - (d n).count.val)) :
    Covered u w W r' (update d n ((d n).act v k e p q o)) z (update x k.no y) := by
  have l : ∀ m v' k', (update d n ((d n).act v k e p q o) m).link v' = some (some k') →
      (d m).link v' = some (some k') ∧ ¬ (m = n ∧ v' = v) ∨ m = n ∧ v' = v ∧ k'.no = k.no := fun m v' k' h' => by
    by_cases e : m = n
    · subst e; rw [update_self] at h'
      by_cases f : v' = v
      · subst f; exact .inr ⟨rfl, rfl, act_no _ _ _ _ h h'⟩
      · exact .inl ⟨by rwa [stops_link _ _ _ _ f] at h', fun z => f z.2⟩
    · rw [update_of_ne e] at h'; exact .inl ⟨h', fun z => e z.1⟩
  have lt := c.lt _ _ _ h
  refine ⟨fun j t => by rw [update_of_ne (by omega)]; exact c.blank j t, fun m v k h => ?_,
    fun m v₁ k₁ m' v' k' h₁ h' e => ?_, fun m v₁ k₁ h₁ => ?_,
    sum_update c.sum hn (by simp only [loss, act_period]; omega)⟩
  · rcases l _ _ _ h with h | h
    · exact c.lt _ _ _ h.1
    · omega
  · rcases l _ _ _ h₁ with h₁ | h₁ <;> rcases l _ _ _ h' with h' | h'
    · exact c.inj _ _ _ _ _ _ h₁.1 h'.1 e
    · exact (h₁.2 (c.inj _ _ _ _ _ _ h₁.1 h (e.trans h'.2.2))).elim
    · exact (h'.2 (c.inj _ _ _ _ _ _ h'.1 h (e.symm.trans h₁.2.2))).elim
    · exact ⟨h₁.1.trans h'.1.symm, h₁.2.1.trans h'.2.1.symm⟩
  · rcases l _ _ _ h₁ with t | ⟨rfl, rfl, t⟩
    · rw [update_of_ne fun e => t.2 (c.inj _ _ _ _ _ _ t.1 h e)]
      have := c.agree _ _ _ t.1
      by_cases e : m = n
      · subst e; rw [update_self]
        exact ⟨this.1, fun j o => (this.2 j o).imp fun _ => .imp fun _ => stops_job _ _ _ _ fun f => t.2 ⟨rfl, f⟩⟩
      · rwa [update_of_ne e]
    · rw [update_self] at h₁ ⊢
      rw [t, update_self]; exact a _ h₁

abbrev Mid.Covered (u w W r : ℕ) (s : Mid g) : Prop := Shipped.Covered u w W r s.w.1 s.w.2.1.2 s.w.2.2.seat

theorem pays_mid {u w W r} (q : Wire) (s : Mid g) (c : s.Covered u w W r)
    (t : ∀ n i, q = .step n i → n < u ∧ InRange g.period.val w W i) :
    Pays (mid (M := M) (Leak := Leak) g shows sh short q s) r fun o k => o.2.Covered u w W k := by
  obtain ⟨⟨d, ⟨key, z⟩, x⟩, out, ks, loads⟩ := s
  dsimp only [Mid.Covered] at c
  rcases q with ⟨n, i⟩ | ⟨n, j, y⟩ | y | n
  · obtain ⟨hn, t⟩ := t n i rfl
    rcases i with v | v | ⟨v, o, e⟩ | y | _ | j <;> simp only [mid, Ideal.world]
    · split
      exacts [.pure (c.opened hn _ _), .pure c]
    · refine .map (pays_ite (fun _ => .pure c) fun _ => .pure (c.less n (fun v' k h => ?_) fun _ => le_rfl))
      have f : v' ≠ v := by rintro rfl; simp at h
      exact ⟨by simpa [f] using h, fun j r t e => by simp [e, Stage.close, f]⟩
    · refine .map ?_
      rcases l : (d n).link v with _ | _ | k
      iterate 2 exact .pure c
      simp only [Option.join, Option.bind, id]
      refine pays_ite (fun _ => .pure c) fun b => ?_
      simp only [keeper, wrap_map, show ((d n).see k o).no = k.no by cases o <;> rfl]
      refine .map (.map ((pays_serve o e _ _ _ _ _ l (c.agree _ _ _ l) b (le_trans ?_ c.sum)).mono fun a k' p => ?_))
      · exact le_self_add.trans (Finset.single_le_sum (f := fun n => loss w W (d n)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hn))
      · obtain ⟨up, p, b⟩ := p
        exact c.acted hn l p.1 (p.2 ▸ b)
    · refine .pure ?_
      obtain ⟨a, b⟩ := t y rfl
      dsimp only
      split
      · exact c
      refine c.less n (fun _ _ h => ⟨h, fun _ _ _ => id⟩) fun _ => ?_
      have := Nat.mul_le_mul_left g.limit.val
        (show left w W (y.val / g.period.val) + 1 ≤ left w W (d n).period by unfold left; omega)
      rw [mul_add] at this
      simp only [loss]; omega
    · exact .pure (c.less n nofun fun _ => le_rfl)
    · refine .pure ?_
      split
      · rename_i e
        refine c.less n (fun _ _ h => ⟨h, fun j' _ _ f => ?_⟩) fun _ => le_rfl
        have : j' ≠ j.val := by rintro rfl; cases e.symm.trans f
        simp [this, f]
      · exact c
  · simp only [mid, Ideal.world]
    refine .pure ?_
    dsimp only
    split
    exacts [c, c.less n (fun _ _ h => ⟨h, fun _ _ _ => id⟩) fun _ => le_rfl]
  · simp only [mid, Ideal.world, wrap_map]
    refine .map (.map ?_)
    cases y <;> simp only [keeper]
    · rw [wrap_map]
      exact .map (pays_idle (idle_turn (Calls.call ..) ..) fun _ => c)
    · exact .pure c
  · exact .pure c

variable {out : Wire → ℕ} {u w W : ℕ} (ho : ∀ n i, out (.step n i) = 0 → n < u ∧ InRange g.period.val w W i)
include ho

theorem stops_mid (A : M.Adv Wire Wire.Ans α) {r} {s : Mid g} (hA : Calls A out 0) (c : s.Covered u w W r) :
    Stops (Prod.fst <$> wrap (mid (Leak := Leak) g shows sh short) A s) r := by
  rw [wrap_eq]
  induction A generalizing r s with
  | pure a => trivial
  | sample p k ih => exact fun x => ih x (cost_inv hA x) c
  | query q k ih =>
    obtain ⟨n1, n2⟩ := cost_inv hA
    rcases q with q | q
    · exact fun x => ih x (n2 x) c
    rw [Comp.sim_query]
    simp only [Sum.elim_inr, Nat.zero_sub] at n1 n2
    show Stops (Prod.fst <$> (_ >>= _)) r
    rw [map_bind]
    exact pays_mid q s c (fun n i e => ho n i (e ▸ Nat.le_zero.1 n1)) _ _ fun o _ p => ih _ (n2 _) p

/-- With `u` clients and `W` periods, Finalize fails at most `limit * u * (W + 1)` times. -/
theorem play_stops {A : M.Adv Wire Wire.Ans α} (hA : Calls A out 0) :
    Stops (midPlay (Leak := Leak) g shows sh short A) (g.limit.val * u * (W + 1)) := by
  refine stops_mid ho A hA ⟨fun _ _ _ => rfl, nofun, nofun, nofun, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (g.limit.val * (W + 1)) fun _ _ => ?_).trans_eq (by simp; ring)
  have := Nat.mul_le_mul_left g.limit.val (show left w W 0 ≤ W by unfold left; omega)
  show g.limit.val - _ + g.limit.val * left w W 0 ≤ _
  rw [mul_add]; omega

theorem play_halts_of {A : M.Adv Wire Wire.Ans α} (hA : Calls A out 0) :
    Halts (midPlay (Leak := Leak) g shows sh short A) (g.limit.val * u * (W + 1)) := (play_stops ho hA).halts

end Sylvanite.Ind.Shipped
