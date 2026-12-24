import Seed.Whole.Witness.Spy
import Seed.Whole.Witness.Sizes
/-! # Secrecy needs the KEM

If a ciphertext shows its shared key, whoever reads the log of an honest session finds all seeds, with no vote and
nobody corrupt. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Real Seed.Witness.Session
open Seed.Session.Frame (Safe Book hshare hparts hstream truePairs)
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  (key : Ct → K) (δ : Dg) (a : F → Option (Post p (τ w Dg)))
/-- The part that dealer i sent to l. -/
def partAt (x : F × F) : Option (Part p (τ w Dg)) := (a x.1).bind (·.2.2.1 x.2)
variable (Y Ss O Rn Sg) in
/-- For each pair, the stream under the key that the ciphertext shows, plus the rest of the part. -/
def unmask : List (F × F) → (F × F → Point p w.τ) → ((F × F → Point p w.τ) → SAdversary w Dg Y Ss O Rn Sg α) →
    SAdversary w Dg Y Ss O Rn Sg α
  | [], y, k => k y
  | x :: L, y, k => match partAt a x with
    | none => unmask L y k
    | some u => .ask (.kem (.game (.hashStream δ x.1 x.2 (key u.1)))) fun o : Option (Option (Point p w.τ)) =>
        unmask L (Function.update y x (o.join.getD 0 + u.2.getD 0)) k
variable (w) (proc : F → Pr) (s₀ : Sg) (c₀ : Rn) (s : S) (M : Finset F) (j : F) (u : U) in
variable (Y Dg Ss O) in
/-- The log hands on all posts of M, reads the dealings, tests the seed and compares. -/
def reader : SAdversary w Dg Y Ss O Rn Sg Bool :=
  honest proc s₀ c₀ M j fun b =>
    let r : w.τ.Run := (s, joinsIn (τ := τ w Dg) s b.1)
    .ask (.kem (.game (.hash (.run r)))) fun o : Option Dg => let δ := o.getD (choice ‹_›)
      unmask Y Ss O Rn Sg key δ b.2 (M ×ˢ M).toList 0 fun y =>
        .ask (.kem (.game (.testSeed r u))) fun t : Option (Option Y) => .ask (.kem (.game (.hashSeed δ u
          (through (w.base.low (p.T s) M) (fun i => (through (M.erase i) (fun l => (y (i, l)).1) 0).1 (p.row u)) 0).1.1)))
          fun c : Option Y => .ret (decide (t.join = c))

variable {sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {sd : Pr ⊕ P → Ss}
  {w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {real : Bool} {z : Draws w Dg Y}
theorem unmask_runs : ∀ (L : List (F × F)) y xs, ∃ xs', Witness.Session.sAfter sig sd w' z xs' = Witness.Session.sAfter sig sd w' z xs ∧
    ∀ (k : _ → SAdversary w Dg Y Ss O Rn Sg α) o, Runs (sHost sig sd w' real z) (k fun x => if x ∈ L then
      ((partAt a x).map fun u => z.stream δ x.1 x.2 (key u.1) + u.2.getD 0).getD (y x) else y x) xs' o →
      Runs (sHost sig sd w' real z) (unmask Y Ss O Rn Sg key δ a L y k) xs o
  | [], y, xs => ⟨xs, rfl, fun _ _ h => by simpa [unmask] using h⟩
  | x :: L, y, xs => by
    rcases e : partAt a x with _ | u
    · obtain ⟨xs', e1, r1⟩ := unmask_runs L y xs
      refine ⟨xs', e1, fun k o h => ?_⟩
      rw [unmask, e]
      refine r1 k o ?_
      convert h using 3 with i
      by_cases c : i = x
      · subst c; simp [e]
      · simp [c]
    · obtain ⟨xs', e1, r1⟩ := unmask_runs L (Function.update y x (z.stream δ x.1 x.2 (key u.1) + u.2.getD 0))
        (.kem (.game (.hashStream δ x.1 x.2 (key u.1))) :: xs)
      refine ⟨xs', e1.trans (kem_after id xs), fun k o h => ?_⟩
      rw [unmask, e]
      refine Runs.ask ?_
      rw [kem_host id]
      refine r1 k o ?_
      convert h using 3 with i
      by_cases c : i = x
      · subst c; simp [e]
      · simp [c]

variable {key} {proc : F → Pr} {s₀ : Sg} {c₀ : Rn} {s : S} {j : F} {u : U}
/-- On fixed draws the reader says true in the real world, and in the other if the fresh value is the seed. -/
theorem reader_runs (hw : w'.Ok N B ε η) (hf : AllFind w') (h : Team w' proc (p.committee s) s)
    (hN : p.f s + 1 < #(p.committee s)) (c : Code w' Dg) (hb : w'.base.low = w.base.low)
    (shows : ∀ ek m, key (w'.base.kem.encaps ek m).1 = (w'.base.kem.encaps ek m).2)
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (all : ∀ π, w.attempt π = s) (ha : w'.attempt = w.attempt)
    (hp : w'.point = w.point) :
    let r := runOf' w' proc (p.committee s) s
    ∃ o, Runs (sHost sig sd w' real z) (reader Y w Dg Ss O key proc s₀ c₀ s (p.committee s) j u) [] o ∧
      (Witness.Session.sAfter sig sd w' z o.2).book.corrupt = ∅ ∧ (Witness.Session.sAfter sig sd w' z o.2).book.votes = ∅ ∧
      (o.1 = true ↔ real = true ∨ z.freshSeed r u = z.seed (z.hash (.run r)) u (through
        (w.base.low (p.T s) (p.committee s)) (fun i => truePairs (Dig.pull c (z.to w')) r i 0 (p.row u)) 0).1.1) := by
  intro r
  set M := p.committee s
  set z₀ := Dig.pull c (z.to w')
  obtain ⟨t2, xJ, eJ, b2, -, d2, val, lift⟩ := honest_runs sd real z s₀ c₀ j hw hf h c ok one all ha hp
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 d2
  replace val := (val _ _ hD).2
  set a := Dig.image c (z.to w') s (deals z₀ r M)
  set δ := z.hash (.run r)
  obtain ⟨xs, e3, r3⟩ := unmask_runs (w := w) (α := Bool) (real := real) (sig := sig) (sd := sd) (w' := w') (z := z) key δ a
    (M ×ˢ M).toList 0 (.kem (.game (.hash (.run r))) :: t2)
  rw [kem_after id] at e3
  set σ := Witness.Session.sAfter sig sd w' z xs
  have f1 : σ.book = {} := by rw [e3]; exact b2
  have f2 : σ.record r = some D := by rw [e3]; exact hD
  have f3 : ∀ v, value σ r D v 0 = value (Witness.Session.sAfter sig sd w' z (t2)) r D v 0 := fun _ => by rw [e3]; rfl
  have safe : Safe { σ.book with seedTests := {(r, u)} } r (p.row u) false := by
    have x : w'.exposedIn ∅ r = ∅ := exposedIn_team h (by simp)
    rw [f1]
    simp only [Safe, x, Bool.false_eq_true, if_false, card_empty, Nat.zero_le, true_and, notMem_empty, false_or,
      filter_false]
    exact (Nat.zero_le _).trans_lt (hw.lt s)
  have f4 : (step (z.to w') σ Safe (.testSeed r u)).book = { σ.book with seedTests := {(r, u)} } := by
    change σ.book.step Safe (.testSeed r u) = _
    rw [test_step (by rw [f1]) (by rw [f1]), if_pos safe]
  have pts : ∀ i ∈ M, ∀ l ∈ M.erase i, ((partAt a (i, l)).map fun u => z.stream δ i l (key u.1) + u.2.getD 0).getD 0 =
      hshare z₀ r i l := fun i hi l hl => by
    have e1 : partAt a (i, l) = hparts z₀ r i l := by
      simp only [partAt, a, Dig.image, deals, Witness.Session.each, if_pos hi]
      rfl
    have e2 : w'.dealt r i l = some (w'.base.kem.encaps (w'.keys (proc l)).1 (w'.coins r i l false)) := by
      rw [Frame.dealt, show r.2 l = some (w'.keys (proc l)) from if_pos (mem_of_mem_erase hl)]
      rfl
    have e3 : hstream z₀ r i l = z.stream δ i l (w'.base.kem.encaps (w'.keys (proc l)).1 (w'.coins r i l false)).2 := by
      rw [hstream, e2]; rfl
    rw [e1, hparts, h.members, if_pos hl, e2]
    simp only [Option.map_some, Option.getD_some, shows, ← e3]
    split_ifs with n
    · have l0 : l ≠ 0 := fun e => hw.zero s (e ▸ mem_of_mem_erase hl)
      rw [hshare, through_node n, if_neg l0]
      exact add_zero _
    · exact add_sub_cancel _ _
  set hd := (through (w.base.low (p.T s) M) (fun i => truePairs z₀ r i 0 (p.row u)) 0).1.1 with ehd
  have t : answerAt w' real z σ (.game (.testSeed r u)) = some (if real then z.seed δ u hd else z.freshSeed r u) := by
    change (σ.record r).bind _ = _
    rw [f2, ehd, ← hb, ← val, ← f3]
    exact if_pos (by rw [show (Call.testSeed r u : Call w Dg).to w' = .testSeed r u from rfl, f4]; simp)
  refine ⟨(decide ((if real then z.seed δ u hd else z.freshSeed r u) = z.seed δ u hd),
    .kem (.game (.hashSeed δ u hd)) :: .kem (.game (.testSeed r u)) :: xs), lift _ _ ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [eJ]
    refine Runs.ask ?_
    rw [kem_host id]
    refine r3 _ _ ?_
    refine Runs.ask ?_
    rw [kem_host id, t, through_congr (y' := fun i => truePairs z₀ r i 0 (p.row u)) fun i hi => ?_]
    · refine Runs.ask ?_
      rw [kem_host id]
      simp only [Option.join_some, Option.some.injEq]
      exact Runs.ret ..
    have hi : i ∈ M := (hw.low _ _ h.many).1 (hb ▸ hi)
    rw [through_congr (y' := fun l => (hshare z₀ r i l).1) fun l hl => ?_,
      through_poly (poly_row hw h.members.ge h.many hi) (by rw [card_erase_of_mem hi]; change p.f s + 1 ≤ _; omega),
      Frame.hshare_zero]
    dsimp only
    rw [if_pos (mem_toList.2 (mem_product.2 ⟨hi, mem_of_mem_erase hl⟩))]
    exact congrArg Prod.fst (pts i hi l hl)
  · rw [kem_after id, kem_after id]
    exact (congrArg Book.corrupt f4).trans (by rw [f1])
  · rw [kem_after id, kem_after id]
    exact (congrArg Book.votes f4).trans (by rw [f1])
  · cases real <;> simp
end General

section Counts
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem all_mono {A : Prog Q R α} {m n : ℕ} (h : A.Calls (fun _ => true) m) (o : Q → Bool) (e : m ≤ n) :
    A.Calls o n := by
  induction A generalizing m n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) e
  | ask x k ih =>
    have : (o x).toNat ≤ 1 := Bool.toNat_le _
    have h1 : 1 ≤ m := h.1
    exact ⟨by omega, fun r => ih r (h.2 r) (by change m - 1 ≤ _; omega)⟩
theorem all_bind {A : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (h : A.Calls (fun _ => true) m)
    (hf : ∀ a, (f a).Calls (fun _ => true) n) : (A.bind f).Calls (fun _ => true) (m + n) := by
  induction A generalizing m with
  | ret a => exact all_mono (hf a) _ (by omega)
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have h1 : 1 ≤ m := h.1
    exact ⟨by change 1 ≤ _; omega, fun r => all_mono (ih r (h.2 r)) _ (by change m - 1 + n ≤ m + n - 1; omega)⟩
theorem all_serve {hd : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (hd x s).Calls (fun _ => true) 2)
    {A : Prog Q R α} {m : ℕ} (h : A.Calls (fun _ => true) m) (s : σ) : (A.serve hd s).Calls (fun _ => true) (2 * m) := by
  induction A generalizing m s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) s
  | ask x k ih =>
    have h1 : 1 ≤ m := h.1
    exact all_mono (all_bind (hh x s) fun r => ih r.1 (h.2 r.1) r.2) _ (by change 2 + 2 * (m - 1) ≤ _; omega)
theorem all_via (g : Q → Q') (b : (x : Q) → R' (g x) → R x) {A : Prog Q R α} {m : ℕ} (h : A.Calls (fun _ => true) m) :
    (A.via fun x => (.ask (g x) fun a => .ret (b x a) : Prog Q' R' (R x))).Calls (fun _ => true) m := by
  induction A generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih _ (h.2 _)⟩
end Counts

section Lift
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  {X Gs Lg Dp : Type} [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg] [Fintype Dp] [Nonempty Dp] [Fintype X]
theorem stage_calls (proc : F → Pr) (M : Finset F) {k : (F → Option (Post p (τ w Dg))) → Prog (KCall w Dg) (KCall.Reply Y) α}
    {n : ℕ} (h : ∀ a, (k a).Calls (fun _ => true) n) (a) :
    (Dig.stage takes proc M k a).Calls (fun _ => true) (#M + n) := by
  rw [Dig.stage, ← length_toList]
  generalize Dig.deliver a M = x
  induction M.toList generalizing a with
  | nil => simpa [Dig.sweep] using h a
  | cons j L ih => exact ⟨by simp; omega, fun y => all_mono (ih _) _ (by simp)⟩
theorem honest_calls {proc : F → Pr} {s₀ : Sg} {c₀ : Rn} {M j} {k : _ → SAdversary w Dg Y Ss O Rn Sg α} {n : ℕ}
    (h : ∀ a, (k a).Calls (fun _ => true) n) : (honest proc s₀ c₀ M j k).Calls (fun _ => true) (16 * #M + n) := by
  have a : (opening (takes (w := w) (Y := Y) (Dg := Dg)) proc M j fun xJ aD => rest takes proc M j (.ret (xJ, aD)) aD).Calls
      (fun _ => true) (#M + (#M + (#M + (#M + (#M + (#M + (#M + (#M + 0)))))))) := by
    unfold opening rest Dig.closing
    repeat first | exact trivial | apply stage_calls | intro _
  refine all_mono (all_bind (all_serve (fun x d => ?_) a []) fun r => h r.1) _ (by omega)
  unfold relay
  split <;> simp only [Prog.Calls, Bool.toNat_true, implies_true, and_true, Nat.reduceLeDiff, true_and]
  intro o
  split_ifs <;> simp [Prog.Calls]
theorem reader_calls (key : Ct → K) (proc : F → Pr) (s₀ : Sg) (c₀ : Rn) (s M j u) :
    (reader Y w Dg Ss O key proc s₀ c₀ s M j u).Calls (fun _ => true) (16 * #M + (#M * #M + 3)) := by
  refine honest_calls fun b => ⟨by simp, fun o => ?_⟩
  have : ∀ (δ : Dg) (k : _ → SAdversary w Dg Y Ss O Rn Sg Bool), (∀ y, (k y).Calls (fun _ => true) 2) →
      ∀ L y, (unmask Y Ss O Rn Sg key δ b.2 L y k).Calls (fun _ => true) (L.length + 2) := fun δ k hk L => by
    induction L with
    | nil => exact fun y => by simpa [unmask] using hk y
    | cons x L ih =>
      intro y
      unfold unmask
      split
      · exact all_mono (ih _) _ (by simp)
      · exact ⟨by simp, fun _ => all_mono (ih _) _ (by simp)⟩
  exact all_mono (this _ _ (fun _ => by simp [Prog.Calls]) _ _) _ (by simp)

variable (Gs Lg Dp) in
/-- An adversary of the game on signed posts, as one of the game on expanded secrets with a random digest. -/
def lifted (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α :=
  (𝒜.via fun x => Seeded.askX (.signed x)).via fun x => call (R := Two (XCall.Reply Y Ss) fun _ => Dp) (.inl x)
theorem lifted_counted {𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α} {n : ℕ} (h : 𝒜.Calls (fun _ => true) n) :
    (lifted Gs Lg Dp 𝒜).Calls (fun _ => true) n :=
  all_via (R' := Two (XCall.Reply Y Ss) fun _ => Dp) .inl (fun _ a => a)
    (all_via (R' := XCall.Reply Y Ss) .signed (fun _ a => a) h)
variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)
/-- The frame and the host on the draws d. -/
abbrev frameAt (d : XDraws w Dg Y Ss Gs Lg) := withSecrets w (expand d).1.1 (onSeeds kem)
abbrev hostAt (H : Signable w Dg ⊕ X → Dp) (d : XDraws w Dg Y Ss Gs Lg) :=
  sHost (hashing sig H) (expand d).2 (frameAt kem d) real (expand d).1.2
omit sig in
theorem xplay_lifted (sg : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) {𝒜 : SAdversary w Dg Y Ss O Rn Sg α} {E}
    {W : XDraws w Dg Y Ss Gs Lg → Prop}
    (h : ∀ d, ∃ o, Runs (sHost sg (expand d).2 (frameAt kem d) real (expand d).1.2) 𝒜 [] o ∧ (E o.1 _
      ((expand d).1.2.to _) (Witness.Session.sAfter sg (expand d).2 (frameAt kem d) (expand d).1.2 o.2) ↔ W d)) :
    xPlay (Gs := Gs) (Lg := Lg) sg real kem (𝒜.via fun x => Seeded.askX (.signed x)) E = share W := by
  have law : ∀ (d : XDraws w Dg Y Ss Gs Lg) (A : SAdversary w Dg Y Ss O Rn Sg α) t,
      (lawWith (fun x xs => .pure (xAnswer sg real kem d xs x, x :: xs))
        (A.via fun x => Seeded.askX (.signed x)) t).map (fun r => (r.1, r.2.filterMap XCall.signed?)) =
      lawWith (fun x xs => .pure (sHost sg (expand d).2 (frameAt kem d) real (expand d).1.2 x xs)) A
        (t.filterMap XCall.signed?) := fun d A => by
    induction A with
    | ret a => exact fun t => PMF.pure_map ..
    | draw q k ih => exact fun t => by simp only [Prog.via, lawWith, PMF.map_bind, ih]
    | ask x k ih =>
      intro t
      change (lawWith _ (.ask (XCall.signed x) _) t).map _ = _
      rw [lawWith, lawWith, PMF.pure_bind, PMF.pure_bind]
      exact ih _ (.signed x :: t)
  rw [← chance_of_runs (h := fun d => sHost sg (expand d).2 (frameAt kem d) real (expand d).1.2) (E := fun a d xs =>
    E a _ ((expand d).1.2.to _) (Witness.Session.sAfter sg (expand d).2 (frameAt kem d) (expand d).1.2 xs)) h,
    xPlay, chance, chance]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (congrArg _ (funext fun d => ?_))
  rw [show ([] : List (SCall w Dg O Rn Sg)) = List.filterMap XCall.signed?
    ([] : List (XCall w Dg O Rn Sg Gs Lg)) from rfl, ← law, PMF.map_comp]
  rfl
theorem play_lifted {𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α} {E} {W : XDraws w Dg Y Ss Gs Lg → Prop}
    (h : ∀ H d, ∃ o, Runs (hostAt sig real kem H d) 𝒜 [] o ∧ (E o.1 _ ((expand d).1.2.to _)
      (Witness.Session.sAfter (hashing sig H) (expand d).2 (frameAt kem d) (expand d).1.2 o.2) ↔ W d)) :
    Whole.play sig real kem (lifted Gs Lg Dp 𝒜) E = share W := by
  have e : ∀ H, xPlay (hashing sig H) real kem (withHash H (lifted Gs Lg Dp 𝒜)) E = share W := fun H => by
    rw [lifted, lift_hash]
    exact xplay_lifted real kem _ (h H)
  simp only [Whole.play, meanH, e, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)
omit sig real in
theorem frame_ok (hw : w.Ok N B ε η)
    (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
    (d : XDraws w Dg Y Ss Gs Lg) : (frameAt kem d).Ok N B ε η :=
  ⟨hw.setup, hw.quorum, hw.point, fun r i j => ⟨fun ρ _ _ e c hc => by
    rw [Frame.dealt, e] at hc
    cases hc
    exact hk _ _, hk _ _⟩, hw.check, hw.streamed, hw.low, hw.sound, hw.slots, hw.flat⟩

variable (Y X Gs Lg) in
omit real in
/-- Take the session's premises, a KEM that never fails and whose shared key is a function of the ciphertext alone, any
scheme whose honest signatures verify, decoders that find, and one attempt in which all of f + 2 or more parties take
part. With nobody corrupt and no vote, the reader says true for certain on the true seed, and with chance 1 / |Y| at
most on a fresh value. -/
theorem needs_kem (hw : w.Ok N B ε η) (hf : AllFind w) {proc : F → Pr} {s : S} (h : Team w proc (p.committee s) s)
    (hN : p.f s + 1 < #(p.committee s)) (c : Code w Dg) (key : Ct → K)
    (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
    (shows : ∀ ek m, key (kem.encaps ek m).1 = (kem.encaps ek m).2)
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (all : ∀ π, w.attempt π = s) (s₀ : Sg) (c₀ : Rn) (j : F) (u : U) :
    let 𝒜 := lifted Gs Lg Dp (reader Y w Dg Ss (X ⊕ O) key proc s₀ c₀ s (p.committee s) j u)
    Whole.play sig true kem 𝒜 (fun b _ _ σ => b = true ∧ σ.book.corrupt = ∅ ∧ σ.book.votes = ∅) = 1 ∧
      Whole.play sig false kem 𝒜 (fun b _ _ _ => b = true) ≤ 1 / Fintype.card Y ∧
      𝒜.Calls (fun _ => true) (16 * N + (N * N + 3)) := by
  let c' (d : XDraws w Dg Y Ss Gs Lg) : Code (frameAt kem d) Dg :=
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩
  have run := fun real (H : Signable w Dg ⊕ X → Dp) (d : XDraws w Dg Y Ss Gs Lg) => reader_runs (real := real)
    (sig := hashing sig H) (sd := (expand d).2) (z := (expand d).1.2) (s₀ := s₀) (c₀ := c₀) (j := j) (u := u)
    (frame_ok kem hw hk d) hf ⟨h.proc, h.sub, h.many⟩ hN (c' d) rfl shows (fun b s m c => ok b s _ c) one all rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [play_lifted (W := fun _ => True) sig true kem fun H d => ?_, share_true]
    obtain ⟨o, r, a, b, e⟩ := run true H d
    exact ⟨o, r, iff_true_intro ⟨e.2 (.inl rfl), a, b⟩⟩
  · let r (d : XDraws w Dg Y Ss Gs Lg) : w.τ.Run := runOf' (frameAt kem d) proc (p.committee s) s
    let y (d : XDraws w Dg Y Ss Gs Lg) : Y := d.1.1.2.seed (d.1.1.2.hash (.run (r d))) u (through (w.base.low (p.T s)
      (p.committee s)) (fun i => truePairs (Dig.pull (c' d) ((expand d).1.2.to _)) (r d) i 0 (p.row u)) 0).1.1
    rw [play_lifted (W := fun d => d.1.1.2.freshSeed (r d) u = y d) sig false kem fun H d => by
      obtain ⟨o, r, -, -, e⟩ := run false H d
      exact ⟨o, r, e.trans (or_iff_right nofun)⟩]
    let put (d : XDraws w Dg Y Ss Gs Lg) (x : w.τ.Run → U → Y) : XDraws w Dg Y Ss Gs Lg :=
      (((d.1.1.1, { d.1.1.2 with freshSeed := x }), d.1.2), d.2)
    have hr : ∀ d x, r (put d x) = r d := fun _ _ => rfl
    have hy : ∀ d x, y (put d x) = y d := fun _ _ => rfl
    have := Tree.card_meets_le (Ω := XDraws w Dg Y Ss Gs Lg) (fun d => d.1.1.2.freshSeed (r d) u)
      (fun d g => put d (Function.update d.1.1.2.freshSeed (r d) (Function.update (d.1.1.2.freshSeed (r d)) u g)))
      (fun _ _ => by simp only [hr]; simp [put]) (fun _ => by simp [put]) (fun _ _ _ => by simp only [hr]; simp [put])
      univ (fun _ _ _ => mem_univ _) (fun d => {y d}) (fun _ _ _ => by rw [hy]) 1 (fun _ _ => by simp)
    simp only [mem_singleton, card_univ] at this
    have h : (#{d : XDraws w Dg Y Ss Gs Lg | d.1.1.2.freshSeed (r d) u = y d} : ℝ) * Fintype.card Y ≤
      1 * Fintype.card (XDraws w Dg Y Ss Gs Lg) := by exact_mod_cast this
    unfold share
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)]
    convert h
  · have n := (hw.setup.2.1 s).2.1
    exact all_mono (lifted_counted (reader_calls ..)) _ (by have := Nat.mul_le_mul n n; omega)
end Lift

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop)
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
/-- At the sizes of the specification, with a KEM whose ciphertext is its key and toy signatures, the reader keeps the
counts and tells a seed of 25 parties from a fresh value with advantage 1 - 2^-256 at least. -/
theorem weak_kem (hV : Fintype.card V ≤ 2 ^ 15) (u : U) :
    let 𝒜 := lifted Key Long Digest (reader Key (wide Unit row keyed) Digest Key (Unit ⊕ Unit) id procOf none () ()
      (pts 25) 1 u)
    Whole.Sizes (wide Unit row keyed) Digest Digest Key Long toyKem ∧ Whole.Counted 𝒜 (2 ^ 64) ∧
      𝒜.Calls (fun _ => true) 1028 ∧
      Whole.play (fun _ => toySig _) true toyKem 𝒜
        (fun b _ _ σ => b = true ∧ σ.book.corrupt = ∅ ∧ σ.book.votes = ∅) = 1 ∧
      Whole.play (fun _ => toySig _) false toyKem 𝒜 (fun b _ _ _ => b = true) ≤ 1 / 2 ^ 256 := by
  have z := (sizes_met Unit row keyed (by simp) hV Unit).1
  obtain ⟨c⟩ := Real.exists_code (Dg := Digest) z.ok (by rw [ZMod.card]; norm_num) z.fits.1 z.fits.2
  have t : Team (wide Unit row keyed) procOf (pts 25) () :=
    ⟨fun j hj => ⟨rfl, by simp [procOf, wide, hj]⟩, Subset.refl _, by rw [card_pts le_rfl]; change 17 ≤ 25; norm_num⟩
  obtain ⟨a, b, n⟩ := needs_kem Key Unit Key Long (fun _ => toySig (Digest ⊕ Unit)) toyKem z.ok
    (fun _ _ => ⟨decoder_finds _, decoder_finds _, decoder_finds _⟩) t
    (by change 8 + 1 < #(pts 25); rw [card_pts le_rfl]; norm_num) c id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun π => Prod.ext rfl (by simp [procOf, wide])) (fun _ => rfl) none () 1 u
  refine ⟨z, ⟨le_rfl, all_mono n _ (by norm_num), all_mono n _ (by norm_num)⟩, n, a, b.trans_eq ?_⟩
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
end Seed.Witness.Whole
