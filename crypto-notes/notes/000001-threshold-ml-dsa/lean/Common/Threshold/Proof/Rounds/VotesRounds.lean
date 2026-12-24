import Common.Threshold.Statement.Rounds.Votes
import Common.Threshold.Proof.Rounds.Meek
import Common.Threshold.Proof.VotesForge
/-! # The rounds of the votes: what the coordinator has at their end -/
noncomputable section
namespace Common.Threshold.Rounds.Votes
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp Sigs
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : Ballot N → Bytes} {π : Policy N Γ}
variable {g : (x : Q) → R x} {a : Fin N × ℕ} {L : ℕ} {M : Model (votes code π)} {s : ℕ} {l : List (Record (votes code π))}

variable (g) in
/-- Party `c` was asked in the run, and no valid vote came back. -/
def Lacks (pub : Fin N → Γ.PK) (r : Request (VoteTypes N Γ)) (run : ℕ) (c : Fin N) (fs : List (Frame (votes code π))) : Prop :=
  ∃ f ∈ fs, f.card = c ∧ f.input = (run, .inl (.sign r)) ∧
    ∀ v ∈ f.heard.join, ¬ Sure g (Γ.verify (pub c) (code (ballotOf r)) v.2.2.2)
variable (g code) in
def AllValid (pub : Fin N → Γ.PK) (r : Request (VoteTypes N Γ)) (got : Fin N → Option Γ.Sig) : Prop :=
  ∀ c v, got c = some v → Valid g code pub (c, ballotOf r, v)
/-- Each vote came in a reply. -/
def Heard (got : Fin N → Option Γ.Sig) (fs : List (Frame (votes code π))) : Prop :=
  ∀ c v, got c = some v → ∃ f ∈ fs, f.card = c ∧ ∃ w, f.heard = some (some w)
theorem collect_leads (hD : DetVerifier Γ) (pub) (h P₀ P m) (hP : P ⊆ P₀ ∧ P ⊆ h.com.parties) (n k : ℕ) (got) (z : Place (votes code π))
    (set : Settled (coordinator code π a L) s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (low : Below k (z.2.1.flatten ++ l.flatMap (·.frames))) (val : AllValid code g pub ⟨h, P, m, a⟩ got)
    (par : ∀ f ∈ z.2.1.flatten, f.card ∈ (Task.sign h P₀ m).parties) (src : Heard got z.2.1.flatten) :
    Leads g (coordinator code π a L) s M (.sign h P₀ m) l (collect code π pub s ⟨h, P, m, a⟩ n k got) z fun got' z' =>
      Below (k + n) (z'.2.1.flatten ++ l.flatMap (·.frames)) ∧ (∀ f ∈ z.2.1.flatten, f ∈ z'.2.1.flatten) ∧
      (AllValid code g pub ⟨h, P, m, a⟩ got' ∧ Heard got' z'.2.1.flatten) ∧ (∀ c, got' c = none → got c = none) ∧
      (¬ Enough ⟨h, P, m, a⟩ got' → ∀ c ∈ P, got' c = none → ∀ i < n,
        Lacks g pub ⟨h, P, m, a⟩ (Nat.pair s (k + i)) c z'.2.1.flatten) := by
  induction n generalizing k got z with
  | zero => exact ⟨low, fun _ h => h, ⟨val, src⟩, fun _ h => h, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [collect]
    split_ifs with en
    · exact ⟨fun f hf => (low f hf).trans_le (Nat.le_add_right _ _), fun _ h => h, ⟨val, src⟩, fun _ h => h, fun h => absurd en h⟩
    rw [call_bind]
    intro u c' said pl
    refine (leads_bind _ _ _ _).2 ((leads_oracles _ _ _).2 fun ok hok => ?_)
    have each := mem_support_each g _ ok hok
    refine (ih (k + 1) _ _ (set.round pl) (low.round set (fun c x e => ?_) pl) (fun c v e => ?_) (fun f hf => ?_) fun c v e => ?_).mono
      fun got' z' ⟨b, sub, v, no, miss⟩ => ⟨by rwa [Nat.add_assoc, Nat.add_comm 1] at b, fun f hf => sub f ?_, v,
        fun c e => (Option.or_eq_none_iff.1 (no c e)).1, fun ne c hc e i hi => ?_⟩
    · split_ifs at e; cases e; simp
    · rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
      · exact val c v e
      · split_ifs at e with o
        have := each c
        rw [e] at this
        exact (sure_iff g (hD _ _ _) this).1 o
    · simp only [after, List.flatten_cons] at hf
      exact (List.mem_append.1 hf).elim (fun q => (mem_framesOf.1 q).1) (par f)
    · simp only [after, List.flatten_cons]
      rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
      · obtain ⟨f, hf, q⟩ := src c v e; exact ⟨f, List.mem_append_right _ hf, q⟩
      · split_ifs at e
        obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 e
        obtain ⟨f, hf, q, q'⟩ := frame_of_heard par (Option.join_eq_some_iff.1 hw)
        exact ⟨f, List.mem_append_left _ hf, q, w, q'⟩
    · simp only [after, List.flatten_cons]; exact List.mem_append_right _ hf
    · rcases i with _ | i
      · obtain ⟨g₀, g₁⟩ := Option.or_eq_none_iff.1 (no c e)
        obtain ⟨y, -, hd, fr⟩ := frame_of_sent (said := said) (sent_some.2 ⟨if_pos ⟨hc, g₀⟩, fits_fresh (t := .sign h P₀ m) (y := .sign ⟨h, P, m, a⟩)
          (fun _ => rfl) (by simp [Task.parties, Task.old, hP.1 hc]) ⟨rfl, rfl, hP.2⟩ low⟩) pl
        refine ⟨_, sub _ (by simp only [after, List.flatten_cons]; exact List.mem_append_left _ fr), rfl, rfl, fun v hv sure => ?_⟩
        have := each c
        have hv' : (said c).join = some v := hv
        simp only [hd, hv', Option.map_some, Option.elim_some] at this g₁
        rw [if_pos (sure _ this)] at g₁; cases g₁
      · have := miss ne c hc e i (Nat.lt_of_succ_lt_succ hi)
        rwa [Nat.add_assoc, Nat.add_comm 1] at this
theorem collect_rounds (pub r) (n k : ℕ) (got) : (collect code π pub s r n k got).Calls Act.isRound n := by
  induction n generalizing k got with
  | zero => trivial
  | succ n ih =>
    rw [collect]
    refine Prog.Calls.ite trivial (Prog.Calls.bind_le (Prog.Calls.call_one _) (b := n) (fun o => ?_) (by omega))
    exact Prog.Calls.bind_le (oracles_rounds _) (fun _ => ih _ _) (by omega)
theorem few_rounds : FewRounds := by
  intro Q R N Γ code π a L pub s t k
  refine Prog.Calls.map ?_
  cases t with
  | sign h P m => exact Prog.Calls.ite (collect_rounds ..).map trivial
  | _ => trivial

variable (code π) in
/-- Machine `c` as a signer. -/
def signer (c : Fin N) : Signer (votes code π) Γ N where
  i := c
  j := c
  pk pub := pub c
  sk d := d.sk
  job _ | .sign r => if c ∈ r.signers ∧ Sound r then some (code (ballotOf r)) else none | _ => none
  got o := o.map (·.2.2.2)
  mk' ks := (fun i => (ks i).1, desks ks, ())
  setup := rfl
  keys _ := ⟨rfl, rfl⟩
  keep bad run x _ st z := leaves_served _ _ (step_sk c run x st) z
  signs run y m e bad k st z := by
    cases y with
    | sign r =>
      dsimp only at e
      split_ifs at e with h
      cases e
      simp only [if_pos h]
      exact ⟨_, serve_onOracles .., fun s => by cases s <;> rfl⟩
    | _ => cases e
/-- The runs of the session with the number `n`. -/
def block (s L n : ℕ) : Finset ℕ := (range L).image fun i => Nat.pair s (n * L + i)
theorem card_block (s L n : ℕ) : #(block s L n) = L := by
  rw [block, card_image_of_injective _ fun i j e => by simpa using (Nat.pair_eq_pair.1 e).2, card_range]

variable (g a L s) in
/-- What the record of the session with the number `k` shows. -/
def Shows (pub : Fin N → Γ.PK) (k : ℕ) (r : Record (votes code π)) : Prop := match r.task with
  | .sign h P m => let q : Request (VoteTypes N Γ) := ⟨h, P ∩ h.key.2, m, a⟩
    if Sound q then ∃ got, (AllValid code g pub q got ∧ Heard got r.frames) ∧ if Enough q got then r.verdict = { sig := some got } else
      r.verdict = { found := silent {c ∈ q.signers | got c = none} } ∧
        ∀ c ∈ q.signers, got c = none → ∀ i < L, Lacks g pub q (Nat.pair s (k * L + i)) c r.frames
    else r.verdict = { found := silent P }
  | _ => r.verdict = {}
theorem Shows.key {pub k} {r : Record (votes code π)} (h : Shows g a L s pub k r) : r.verdict.key = none := by
  unfold Shows at h
  split at h
  · dsimp only at h
    split_ifs at h
    · obtain ⟨got, -, h⟩ := h
      split_ifs at h
      exacts [by rw [h], by rw [h.1]]
    · rw [h]
  · rw [h]
variable (g a L s) in
structure Inv (m : ℕ) (u : Mail (votes code π)) (l : List (Record (votes code π))) (c : Config (votes code π)) : Prop where
  sane : Sane (coordinator code π a L) s (l.flatMap (·.frames)) u c
  count : m = l.length * L
  low : Below m (l.flatMap (·.frames))
  shows : ∀ r l', r :: l' <:+ l → Shows g a L s c.log.pub l'.length r
theorem Inv.start (C r) : Inv g a L s 0 (fun _ => none) [] (start (S := votes code π) C r) :=
  ⟨.start C r, by simp, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
theorem Inv.moves (op : Open M s) {m} {x y : Mail (votes code π) × Config (votes code π)} (h : Inv g a L s m x.1 l x.2)
    (mv : Moves g (coordinator code π a L) s M x y) : Inv g a L s m y.1 l y.2 :=
  ⟨h.sane.moves op.1 mv, h.count, h.low, fun r l' q => mv.pub ▸ h.shows r l' q⟩
theorem Inv.session (hD : DetVerifier Γ) (op : Open M s) {m u c} (h : Inv g a L s m u l c) (t) :
    Leads g (coordinator code π a L) s M t l ((coordinator code π a L).lead c.log.pub s t m) (u, [], c) fun x z =>
      Inv g a L s x.2 z.1 (closing t l x.1 z) z.2.2 := by
  have key : Leads g (coordinator code π a L) s M t l ((coordinator code π a L).lead c.log.pub s t m) (u, [], c) fun x z =>
      x.2 = m + L ∧ Below (m + L) (z.2.1.flatten ++ l.flatMap (·.frames)) ∧ Shows g a L s c.log.pub l.length ⟨t, z.2.1, x.1⟩ := by
    have low : Below (m + L) (l.flatMap (·.frames)) := fun f hf => (h.low f hf).trans_le (Nat.le_add_right _ _)
    cases t with
    | sign h' P msg =>
      dsimp only
      split_ifs with sd
      · rw [Pg.map_map, Pg.map_eq, leads_bind]
        refine (collect_leads hD _ h' P _ msg ⟨inter_subset_left, sd.1 ▸ inter_subset_right⟩ L m _ (u, [], c) h.sane.set h.low
          (fun _ _ e => by cases e) (fun _ h => by simp at h) fun _ _ e => by cases e).mono fun got z ⟨b, _, v, _, miss⟩ => ⟨rfl, b, ?_⟩
        simp only [Shows, if_pos sd]
        refine ⟨got, v, ?_⟩
        split_ifs with en
        exacts [if_pos en, ⟨if_neg en, h.count ▸ miss en⟩]
      · exact ⟨rfl, low, by simp only [Shows, if_neg sd]⟩
    | _ => exact ⟨rfl, low, rfl⟩
  have pub := leads_inv (g := g) (K := coordinator code π a L) (s := s) (M := M) (t := t) (l := l)
    (I := fun z => z.2.2.log.pub = c.log.pub) (fun z _ _ _ _ h p => p.pub.trans h) (fun _ _ h _ _ _ => h)
    ((coordinator code π a L).lead c.log.pub s t m) (u, [], c) rfl
  refine ((key.and pub).and (Sane.leads op.1 _ (z := (u, [], c)) h.sane)).mono fun x z ⟨⟨⟨e, b, sh⟩, p⟩, sn⟩ =>
    ⟨sn, by rw [e, h.count, List.length_cons]; ring, e ▸ b, fun r l' q => ?_⟩
  rcases List.suffix_cons_iff.1 q with q | q
  · cases q; exact p ▸ sh
  · exact p ▸ h.shows r l' q
/-- A clean signer that was on time and gave no valid vote in each round failed in each run of the session. -/
theorem slipped {past u k} {c : Config (votes code π)} {r : Record (votes code π)} {q : Request (VoteTypes N Γ)} {j : Fin N}
    (sn : Sane (coordinator code π a L) s past u c) (sub : ∀ f ∈ r.frames, f ∈ past) (cl : c.log.Clean j) (timely : ¬ r.Missed j)
    (hj : j ∈ q.signers) (sd : Sound q) (miss : ∀ i < L, Lacks g c.log.pub q (Nat.pair s (k * L + i)) j r.frames) :
    (signer code π j).Slipped (block s L k) g c.log := by
  have one : ∀ run ∈ block s L k, ∃ o n, .step j run (.inl (.sign q)) o n ∈ c.log.events ∧
      (signer code π j).Fails g (c.log.pub j) run (.sign q) o := by
    intro run hr
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
    obtain ⟨f, hf, rfl, e, no⟩ := miss i (mem_range.1 hi)
    obtain ⟨y, hy, j', rfl, ev⟩ := sn.step (sub f hf) cl (not_not.1 fun n => timely ⟨f, hf, rfl, n⟩)
    rw [e] at ev
    refine ⟨_, _, ev, _, if_pos ⟨hj, sd⟩, fun ⟨v, hv, sure⟩ => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact no w (by rw [hy]; exact hw) sure
  refine ⟨fun run hr y o n ev => ?_, fun run hr => (one run hr).elim fun o ⟨n, ev, _⟩ => ⟨_, o, n, ev⟩⟩
  obtain ⟨o', n', ev', f⟩ := one run hr
  obtain ⟨rfl, rfl⟩ := sn.once _ _ _ _ _ _ _ _ ev ev'
  exact f
theorem mem_silent {P : Finset (Fin N)} {f : Finding (VoteTypes N Γ)} : f ∈ silent P ↔ ∃ c ∈ P, f = ⟨{c}, true⟩ := by
  simp [silent, eq_comm]
theorem sound_iff {h : Holding (VoteTypes N Γ)} {P m} : Sound ⟨h, P ∩ h.key.2, m, a⟩ ↔ h.com = ⟨h.key.1, h.key.2, ()⟩ :=
  ⟨And.left, fun e => ⟨e, inter_subset_right⟩⟩
/-- Each of the three goals is won only if a signer failed in each run of the last session. -/
theorem leaf (op : Open M s) {m u} {c : Config (votes code π)} (h : Inv g a L s m u l c) :
    let K := coordinator code π a L
    True ∈ (fixed g (K.stalled M {} s l c)).support ∨ True ∈ (fixed g (K.framed M 1 s l c)).support ∨
      True ∈ (fixed g (K.unexplained M {} 1 s l c)).support →
    ∃ j ∈ (univ : Finset (Fin N)), (signer code π j).Slipped (block s L (l.length - 1)) g c.log := by
  intro K won
  obtain ⟨r, l', rfl, safe, d, hd, w⟩ : ∃ r l', l = r :: l' ∧ r.task.Safe M c.log ∧ ∃ d ∈ (fixed g (K.done s M c.log r l')).support,
      (∃ f ∈ r.verdict.found, ¬ K.Stands s c.log r l' 1 f) ∨ K.Due c.log.pub r.task ∧ ¬ d ∧
        (r.task.Has {} (K.Ready s c.log r l') ∨
          r.task.Has {} (fun _ => True) ∧ ∀ f ∈ r.verdict.found, ¬ K.Stands s c.log r l' 1 f) := by
    rcases won with w | w | w <;> obtain ⟨r, l', e, safe, -, d, hd, b, hb, w⟩ := goal_won w <;>
      simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;>
      refine ⟨r, l', e, safe, d, hd, ?_⟩
    exacts [.inr ⟨w.1, w.2.2, .inl w.2.1⟩, .inl w, .inr ⟨w.1, w.2.2.1, .inr ⟨w.2.1, w.2.2.2⟩⟩]
  have sh := h.shows r l' List.suffix_rfl
  have sub : ∀ f ∈ r.frames, f ∈ (r :: l').flatMap (·.frames) := fun f hf => List.mem_append_left _ hf
  have holds := holds_given (w := c.log) (l := l') fun q hq => by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
    exact (h.shows q l₂ ((List.suffix_append _ _).trans (List.suffix_cons _ _))).key
  obtain ⟨t, rs, v⟩ := r
  cases t with
  | sign h' P msg =>
    have stands : ∀ j ∈ P, ¬ K.Stands s c.log ⟨.sign h' P msg, rs, v⟩ l' 1 ⟨{j}, true⟩ →
        K.Able s c.log ⟨.sign h' P msg, rs, v⟩ l' j ∧ ¬ K.Late ⟨.sign h' P msg, rs, v⟩ l' j := fun j hj n => by
      by_contra q
      exact n ⟨by simpa [Task.parties, Task.old, Task.new] using hj, by simp, j, mem_singleton_self j, .inr ⟨rfl, q⟩⟩
    have pos : 0 < h'.com.T := op.2 _ _ (safe.2.2 _ rfl).1
    simp only [Shows] at sh
    split_ifs at sh with sd
    · obtain ⟨got, val, sh⟩ := sh
      split_ifs at sh with en
      · subst sh
        rcases w with ⟨f, hf, -⟩ | ⟨-, nd, -⟩
        · cases hf
        · exact (nd (votes_verify (π := π) _ _ got val.1 inter_subset_right en d hd)).elim
      obtain ⟨ev, miss⟩ := sh
      have fin : ∀ j ∈ P ∩ h'.key.2, got j = none → K.Able s c.log ⟨.sign h' P msg, rs, v⟩ l' j ∧ ¬ K.Late ⟨.sign h' P msg, rs, v⟩ l' j →
          ∃ j ∈ (univ : Finset (Fin N)), (signer code π j).Slipped (block s L l'.length) g c.log := fun j hj e ok =>
        ⟨j, mem_univ _, slipped h.sane sub ok.1.1 (fun q => ok.2 (.inl q)) hj sd (miss j hj e)⟩
      have lack : ∀ X : Finset (Fin N), X ⊆ P → P ⊆ h'.com.parties → h'.com.T ≤ #X → ∃ j ∈ X, j ∈ P ∩ h'.key.2 ∧ got j = none := by
        intro X x p hT
        rw [sd.1] at p hT
        by_contra n
        refine en (hT.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_inter.2 ⟨x hj, p (x hj)⟩, ?_⟩))
        exact Option.isSome_iff_ne_none.2 fun e => n ⟨j, hj, mem_inter.2 ⟨x hj, p (x hj)⟩, e⟩
      rcases w with ⟨f, hf, n⟩ | ⟨due, -, has | ⟨has, n⟩⟩
      · obtain ⟨j, hj, rfl⟩ := mem_silent.1 (by rwa [ev] at hf)
        exact fin j (mem_filter.1 hj).1 (mem_filter.1 hj).2 (stands j (mem_inter.1 (mem_filter.1 hj).1).1 n)
      · obtain ⟨X, x₁, x₂, x₃⟩ := has_old has rfl
        obtain ⟨j, hj, x, e⟩ := lack X x₁ (due.1 _ rfl) x₂
        exact fin j x e (x₃ j hj)
      · obtain ⟨X, x₁, x₂, -⟩ := has_old has rfl
        obtain ⟨j, hj, x, e⟩ := lack X x₁ (due.1 _ rfl) x₂
        exact fin j x e (stands j (mem_inter.1 x).1 (n _ (by rw [ev]; exact mem_silent.2 ⟨j, mem_filter.2 ⟨x, e⟩, rfl⟩)))
    · subst sh
      have un : ∀ j ∈ P, ¬ K.Able s c.log ⟨.sign h' P msg, rs, { found := silent P }⟩ l' j := fun j hj ab =>
        sd (sound_iff.2 ((holds h' j).1 (ab.2.1 _ rfl hj)))
      exfalso
      rcases w with ⟨f, hf, n⟩ | ⟨-, -, has | ⟨has, n⟩⟩
      · obtain ⟨j, hj, rfl⟩ := mem_silent.1 hf
        exact un j hj (stands j hj n).1
      · obtain ⟨X, x₁, x₂, x₃⟩ := has_old has rfl
        obtain ⟨j, hj⟩ := card_pos.1 (pos.trans_le x₂)
        exact un j (x₁ hj) (x₃ j hj).1
      · obtain ⟨X, x₁, x₂, -⟩ := has_old has rfl
        obtain ⟨j, hj⟩ := card_pos.1 (pos.trans_le x₂)
        exact un j (x₁ hj) (stands j (x₁ hj) (n _ (mem_silent.2 ⟨j, x₁ hj, rfl⟩))).1
  | prepare =>
    obtain rfl : v = {} := sh
    rcases w with ⟨f, hf, -⟩ | ⟨-, nd, -⟩
    · cases hf
    · simp [Coordinator.done] at hd; exact (nd hd).elim
  | _ =>
    obtain rfl : v = {} := sh
    rcases w with ⟨f, hf, -⟩ | ⟨due, -⟩
    · cases hf
    · exact due.2.2.elim
/-- At fixed oracles each goal is won at most as often as some signer fails in each run of the last session. -/
theorem goals_le (hD : DetVerifier Γ) (B : Cheaters (votes code π)) (op : Open M B.name) (C n) (win)
    (hw : let K := coordinator code π a L; win = K.stalled M {} ∨ win = K.framed M 1 ∨ win = K.unexplained M {} 1) (g) :
    (coordinator code π a L).adv B M (.fixed g) C n win ≤ ∑ j : Fin N, M.adv (.fixed g) C
      ((signer code π j).slip (block B.name L (n - 1))) ((coordinator code π a L).beside B n) := by
  refine game_le_sum univ _ _ _ C fun y hy won => ?_
  obtain ⟨e, m, u, I⟩ := life_ends B C n (Inv g a L B.name) (fun r _ => .start C r) (fun _ _ _ _ h m => h.moves op m)
    (fun _ _ _ _ t h => h.session hD op t) y hy
  obtain ⟨j, hj, sl⟩ := leaf op I (by rcases hw with rfl | rfl | rfl <;> tauto)
  exact ⟨j, hj, fun b hb => by rw [Signer.slip_fixed hD, PMF.support_pure, Set.mem_singleton_iff] at hb; rw [hb, ← e]; exact sl⟩
theorem sum_le {f : Fin N → ℝ} {e : ℝ} (h : ∀ j, f j ≤ e) : ∑ j, f j ≤ N * e := by
  simpa using sum_le_card_nsmul univ f e fun j _ => h j
theorem meet : Meet := by
  intro Q R N Γ code π a L g G ε δ hD δ0 hε hδ B M C n op
  refine ⟨(goals_le hD B op C n _ (.inl rfl) g).trans ?_, (goals_le hD B op C n _ (.inr (.inl rfl)) g).trans ?_,
    (goals_le hD B op C n _ (.inr (.inr rfl)) g).trans ?_⟩ <;>
  exact sum_le fun j => (slip_fixed_le g hD δ0 hε hδ).trans_eq (by rw [card_block])
theorem meet_random : MeetRandom := by
  intro Q R _ N Γ code π a L ν G ε δ s h c hD hc δ0 hε hδ B M C n op sp
  refine ⟨(random_le_sum ν univ _ _ (goals_le hD B op C n _ (.inl rfl))).trans ?_,
    (random_le_sum ν univ _ _ (goals_le hD B op C n _ (.inr (.inl rfl)))).trans ?_,
    (random_le_sum ν univ _ _ (goals_le hD B op C n _ (.inr (.inr rfl)))).trans ?_⟩ <;>
  exact sum_le fun j => (slip_random_le ν hD hc δ0 hε hδ sp (Witness.answer_calls M hc)).trans_eq (by rw [card_block])
theorem collect_oracles {c : ℕ} (hc : Costs Γ c) (pub r) (n k : ℕ) (got) :
    (collect code π pub s r n k got).Calls asks (c * N * n) := by
  induction n generalizing k got with
  | zero => trivial
  | succ n ih =>
    rw [collect]
    refine Prog.Calls.ite trivial (Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (b := c * N * (n + 1)) (fun o => ?_) (by omega))
    refine Prog.Calls.bind_le (oracles_asks (Prog.Calls.each (a := c) fun j => ?_))
      (fun _ => ih _ _) (le_of_eq (by ring))
    dsimp only
    cases (o j).join
    exacts [trivial, hc.2.2 _ _ _]
theorem obedient_spends : ObedientSpends := by
  intro Q R N Γ code π a L name next n c hc x
  have := life_calls (K := coordinator (Γ := Γ) code π a L) (c := c) (L := L) (h := c * N * L) (fun i run x _ st => step_calls hc i run x st)
    (fun pub s t m => ⟨few_rounds _ _ _ _ _ _ _ _ _ _ _ _, Prog.Calls.map (by
      cases t with
      | sign => exact Prog.Calls.ite (collect_oracles hc ..).map trivial
      | _ => trivial)⟩) name next x.1 n 0 ((obedient name next).first x) (fun _ => none) []
  simp only [Fintype.card_fin] at this
  exact ⟨this.1, this.2.mono (le_of_eq (by ring))⟩
end Common.Threshold.Rounds.Votes
