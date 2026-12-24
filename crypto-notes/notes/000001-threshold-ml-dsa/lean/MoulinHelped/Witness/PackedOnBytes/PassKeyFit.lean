import MoulinHelped.Witness.PackedOnBytes.PassKeyLap
import MoulinHelped.Witness.PackedOnBytes.ReachZBytesLap
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5.PassKey
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes
open MoulinHelped.ByteMove.PkWit.Pass

variable {tab : Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script} (ct : Sit → Sit → Bytes) (y : Bytes)
theorem lap_fit2 (ok : S.Ok) {L : Low2 Below S.g h}
    (mk : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inl e → l.task = .keygen 0 → (l.n = 2 → l.seeds = []) → l.sid = List.ofFn S.rid →
      (l.n = 1 → Marked L m l) → (y, z) ∈ (fixed S.g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf S.T l.party else fun _ => none } 0
        (if l.n = 23 then S.wd l.party else 0)).answer (L.core m))).support → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → (y, z) ∈ (fixed S.g ((StepCall.next e r p).answer (L.core m))).support →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (rid : hashOf h "rid" (keyTask y ++ (univ.sort (· ≤ ·)).map S.ν) = List.ofFn S.rid)
    (nu : ∀ i, (S.ν i).length = 64) : Fit2 L (lap S ct y) := by
  refine ⟨.inl rfl, show 31 < 32 + 0 by decide, nu, Fin.val_injective, fun n hn D j hj A l m ⟨b, inj, p⟩ wt la sd hm => ?_,
    fun n _ A z ⟨b, inj, p⟩ => ⟨b, inj, fun j => lvl_next n j ▸ p j⟩, fun h => (h rfl).elim⟩
  have got : (lap S ct y).got h n = S.got n := by simp only [Lap.got, lap, ridOf]; rw [rid]; rfl
  obtain ⟨w1, w2, -, w4, -, -, -, w8, w9⟩ := wt
  have w2 : l.task = tK := w2
  have u := (p j).1; rw [lvl_out hj] at u
  have fin (z' : GameState Tri) (a : ℕ ⊕ ℕ) (b' : OnBytes.Base S z') (f : OnBytes.Frame (A j) (L.core m) z') (r : OnBytes.RunAt S z' j (n + 1) a)
      (new : a = A j ∨ a = .inr (L.core m).2.runs.length) (s : n = 30 → (j, S.key, S.v j) ∈ z'.2.stored) :
      (lap S ct y).P n (insert j D) (update A j a) z' := by
    refine ⟨b', ?_, fun i => ?_⟩
    · rcases new with rfl | rfl
      · rwa [update_eq_self]
      · have new (i) (e : A i = .inr (L.core m).2.runs.length) : False := by
          have := (p i).1; rw [e] at this
          obtain ⟨-, x, hx, -⟩ := this
          exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hx).1
        intro a b e
        by_cases ea : a = j <;> by_cases eb : b = j <;> simp only [ea, eb, update_self, update_of_ne, ne_eq, not_false_eq_true] at e ⊢
        exacts [(new _ e.symm).elim, (new _ e).elim, inj e]
    · by_cases e : i = j
      · subst e; rw [lvl_self, update_self]; exact ⟨r, fun e => s (by omega)⟩
      · rw [lvl_other e, update_of_ne e]; exact ⟨(p i).1.frame f (inj.ne (Ne.symm e)), fun e => f.2.2 ((p i).2 e)⟩
  rw [got]
  rcases e : A j with c | c <;> rw [e] at u la
  · obtain ⟨z', s, b', f, rc, r⟩ := early_step ok b u
    have n22 : n < 23 := u.1
    have e1 (a b : Sit → Option (PairStreams × PairStreams)) : (if l.n = 1 then a else b) = if n = 0 then a else b :=
      if_congr (by rw [show l.n = n + 1 from w4]; simp) rfl rfl
    have st1 := mk l (S.got n) (S.mine n j) m c (.sent (S.B (n + 1) j)) z' la w2 (fun _ => sd rfl)
      (by rw [(w8 (by omega)).1]; exact rid) (fun h1 => hm (by rw [show l.n = n + 1 from w4] at h1; omega))
    rw [e1, show l.party = j from w1] at st1
    obtain ⟨m', a, cm, kp⟩ := st1 (by
      rw [if_congr (P := l.n = 23) (Q := n = 22) (by rw [show l.n = n + 1 from w4]; omega) rfl rfl]; exact s)
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [e]; exact fin z' _ b' (e ▸ f) r (by split_ifs <;> simp [e]) (by omega)
    · rw [if_neg (show ¬ (lap S ct y).st n from show ¬ n = 30 by omega), rc]
  · obtain ⟨z', s, b', f, ln, rc, r⟩ := late_step ok hn b u
    obtain ⟨m', a, cm, kp⟩ := nx l (S.got n) (S.mine n j) m c _ z' la w9 s
    refine ⟨_, m', a, kp, (if_neg fun c => c.2).symm, cm ▸ ?_, cm ▸ ?_⟩
    · rw [if_neg (by omega), e]; exact fin z' _ b' (e ▸ f) r (.inl e.symm) fun e => by simp [rc, e]
    · split_ifs with e' <;> simp [pubs, rc, show (n = 30) = (lap S ct y).st n from rfl, e'] <;> rfl
theorem rounds2 {L : Low2 Below S.g h} (u : Sound tab L.toLow) (F : Fit2 L (lap S ct (yOf h pk)))
    (first : ∃ w m, Round S ct tab L.toLow pk 0 ∅ w m) : ∀ n ≤ 31, ∃ w m, Round S ct tab L.toLow pk n ∅ w m :=
  all_rounds (X := fun n D => ∃ w m, Round S ct tab L.toLow pk n D w m) (fun n hn D j hj ⟨w, m, a, b, c, d, e, f⟩ => by
    obtain ⟨y, w', m', l, l', t, d', -, p1, p2, -, p3, -, -, p4⟩ := Lap.Mid.step2 replies2 F hn hj d
    refine ⟨w', m', a.step u t, ⟨p1.trans b.1, p2.trans b.2⟩, by simp [p3, c], d', fun x mx => ?_, fun i hi => ?_⟩
    · rw [p4] at mx
      rcases List.mem_append.1 mx with mx | mx
      · by_cases s : n = 30
        · subst s; rw [if_pos (show (lap S ct _).st 30 from rfl), List.mem_singleton] at mx; subst mx; exact ⟨rfl, rfl⟩
        · rw [if_neg (show ¬ (lap S ct _).st n from s)] at mx; cases mx
      · exact e x mx
    · rw [p4]
      by_cases s : i = j
      · subst s; rw [lvl_self] at hi; obtain rfl : n = 30 := by omega
        exact ⟨l'.keys, List.mem_append_left _ (by rw [if_pos (show (lap S ct _).st 30 from rfl)]; exact List.mem_singleton.2 rfl)⟩
      · rw [lvl_other s] at hi; exact (f i hi).imp fun _ => List.mem_append_right _)
    (fun n hn ⟨w, m, a, b, c, d, e, f⟩ => ⟨w, m, a, b, c, Lap.Mid.next2 F hn d, e, fun j => lvl_next n j ▸ f j⟩) first
end MoulinHelped.ByteMove.PkWit.R5.PassKey
