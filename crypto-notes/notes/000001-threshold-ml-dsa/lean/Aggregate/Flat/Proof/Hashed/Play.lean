import Aggregate.Flat.Proof.Hashed.Join
import Aggregate.Flat.Proof.Hashed.PlayDefs
import Aggregate.Flat3.Proof.Play
open Aggregate.Iop.Compile Aggregate.Reader

/-! # The honest plan passes the interpreter on each log that it reaches, and its chance, calls and fresh cells -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Outer
open Aggregate.Reader (Nw cut posOf NoSend single_tail)
open Aggregate.Hashed.Plan (Reaches Risk Cost Fresh mapOut mapCell)

/-! ## Plans -/

section
variable {C C' V O O' : Type} {D : C → Option V}
theorem reaches_mapOut {f : O → O'} : ∀ {q : HPlan C V O} {b : O'}, (q.mapOut f).Reaches D b → ∃ a, q.Reaches D a ∧ b = f a
  | .done none, _, h => nomatch h
  | .done (some a), _, h => ⟨a, rfl, (Option.some.inj h).symm⟩
  | .ask _ _, _, ⟨v, h1, h⟩ => let ⟨a, h2, h3⟩ := reaches_mapOut h; ⟨a, ⟨v, h1, h2⟩, h3⟩
  | .seek .., _, ⟨i, hi, v, h1, h2, h⟩ => let ⟨a, h3, h4⟩ := reaches_mapOut h; ⟨a, ⟨i, hi, v, h1, h2, h3⟩, h4⟩
theorem reaches_mapCell {φ : C' → C} : ∀ {q : HPlan C' V O} {a : O}, (q.mapCell φ).Reaches D a → q.Reaches (D ∘ φ) a
  | .done _, _, h => h
  | .ask _ _, _, ⟨v, h1, h⟩ => ⟨v, h1, reaches_mapCell h⟩
  | .seek .., _, ⟨i, hi, v, h1, h2, h⟩ => ⟨i, hi, v, h1, h2, reaches_mapCell h⟩
theorem reaches_asks {a : O} (d : V) : ∀ (cs : List C) {k : List V → HPlan C V O}, (asks cs k).Reaches D a →
    ∃ vs, (∀ j (h : j < cs.length), D cs[j] = some (vs.getD j d)) ∧ (k vs).Reaches D a
  | [], _, h => ⟨[], fun _ h => (Nat.not_lt_zero _ h).elim, h⟩
  | _ :: cs, _, ⟨v, h1, h2⟩ => let ⟨vs, h3, h4⟩ := reaches_asks d cs h2
    ⟨v :: vs, fun | 0, _ => h1 | j + 1, h => h3 j (Nat.lt_of_succ_lt_succ h), h4⟩

/-- From `m` on the cells rise in `rank` along each path, and the plan makes at most `n` calls. -/
def Rises (rank : C → ℕ) : HPlan C V O → ℕ → ℕ → Prop
  | .done _, _, _ => True
  | .ask c k, m, n => m ≤ rank c ∧ 1 ≤ n ∧ ∀ v, Rises rank (k v) (rank c + 1) (n - 1)
  | .seek t _ cell _ k, m, n => (∀ i < t, m ≤ rank (cell i)) ∧ (∀ i j, i < j → j < t → rank (cell i) < rank (cell j)) ∧
      t ≤ n ∧ ∀ i < t, ∀ v, Rises rank (k i v) (rank (cell i) + 1) (n - t)
variable {rank : C → ℕ}
theorem Rises.fresh : ∀ {q : HPlan C V O} {m n : ℕ} {U : Set C}, Rises rank q m n → (∀ c ∈ U, rank c < m) → q.Fresh U
  | .done _, _, _, _, _, _ => trivial
  | .ask c _, _, _, _, ⟨h1, _, h2⟩, hu => ⟨fun e => (hu c e).not_ge h1, fun v => (h2 v).fresh fun c' e => by
      rcases Set.mem_insert_iff.1 e with rfl | e
      · omega
      · have := hu c' e; omega⟩
  | .seek .., _, _, _, ⟨h1, h2, _, h3⟩, hu => by
    refine ⟨fun i hi e => (hu _ e).not_ge (h1 i hi), fun i hi j hj e => by_contra fun ne => ?_,
      fun i hi v => (h3 i hi v).fresh fun c e => ?_⟩
    · rcases lt_or_gt_of_ne ne with lt | lt
      exacts [(h2 i j lt hj).ne (congrArg rank e), (h2 j i lt hi).ne (congrArg rank e.symm)]
    · rcases e with e | ⟨j, hj, rfl⟩
      · have := hu c e; have := h1 i hi; omega
      · rcases (Set.mem_Iic.1 hj).eq_or_lt with rfl | lt
        · omega
        · have := h2 j i lt hi; omega
theorem Rises.cost : ∀ {q : HPlan C V O} {m n : ℕ}, Rises rank q m n → q.Cost n
  | .done _, _, _, _ => trivial
  | .ask _ _, _, _, ⟨_, h1, h2⟩ => ⟨h1, fun v => (h2 v).cost⟩
  | .seek .., _, n, ⟨_, _, h1, h2⟩ => ⟨_, (Nat.add_sub_cancel' h1).le, fun i hi v => (h2 i hi v).cost⟩
theorem Rises.mono : ∀ {q : HPlan C V O} {m n m' n' : ℕ}, Rises rank q m n → m' ≤ m → n ≤ n' → Rises rank q m' n'
  | .done _, _, _, _, _, _, _, _ => trivial
  | .ask _ _, _, _, _, _, ⟨h1, h2, h3⟩, hm, hn => ⟨hm.trans h1, h2.trans hn, fun v => (h3 v).mono le_rfl (by omega)⟩
  | .seek .., _, _, _, _, ⟨h1, h2, h3, h4⟩, hm, hn =>
    ⟨fun i hi => hm.trans (h1 i hi), h2, h3.trans hn, fun i hi v => (h4 i hi v).mono le_rfl (by omega)⟩
theorem Rises.mapOut (f : O → O') : ∀ {q : HPlan C V O} {m n : ℕ}, Rises rank q m n → Rises rank (q.mapOut f) m n
  | .done _, _, _, _ => trivial
  | .ask _ _, _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun v => (h3 v).mapOut f⟩
  | .seek .., _, _, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun i hi v => (h4 i hi v).mapOut f⟩
theorem Rises.mapCell (φ : C' → C) : ∀ {q : HPlan C' V O} {m n : ℕ}, Rises (rank ∘ φ) q m n → Rises rank (q.mapCell φ) m n
  | .done _, _, _, _ => trivial
  | .ask _ _, _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, fun v => (h3 v).mapCell φ⟩
  | .seek .., _, _, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun i hi v => (h4 i hi v).mapCell φ⟩
theorem rises_ask {c : C} {k : V → HPlan C V O} {m n : ℕ} (h1 : m ≤ rank c) (h2 : ∀ v, Rises rank (k v) (rank c + 1) n) :
    Rises rank (.ask c k) m (n + 1) := ⟨h1, Nat.le_add_left _ _, h2⟩
theorem reaches_ask {c : C} {k : V → HPlan C V O} {a : O} (h : Reaches D (.ask c k) a) : ∃ v, D c = some v ∧ (k v).Reaches D a := h
theorem rises_asks {M n : ℕ} : ∀ (cs : List C) {k : List V → HPlan C V O} {m : ℕ},
    cs.Pairwise (fun a b => rank a < rank b) → (∀ c ∈ cs, m ≤ rank c ∧ rank c < M) → m ≤ M →
    (∀ vs, Rises rank (k vs) M n) → Rises rank (asks cs k) m (cs.length + n)
  | [], _, _, _, _, hm, h => (h []).mono hm (by simp)
  | c :: cs, _, _, hp, hc, _, h => by
    rw [List.pairwise_cons] at hp
    have h0 := hc c (by simp)
    exact ⟨h0.1, by simp; omega, fun v => (rises_asks cs hp.2 (fun c' hc' => ⟨hp.1 c' hc', (hc c' (by simp [hc'])).2⟩) h0.2
      fun vs => h (v :: vs)).mono le_rfl (by simp)⟩

variable [Fintype V] [Nonempty V]
theorem risk_mapOut (f : O → O') : ∀ {q : HPlan C V O} {ε : ℝ}, q.Risk ε → (q.mapOut f).Risk ε
  | .done none, _, h => nomatch h.1
  | .done (some _), _, h => ⟨rfl, h.2⟩
  | .ask _ _, _, h => fun v => risk_mapOut f (h v)
  | .seek .., _, ⟨h1, h2, ε', h3, h4, h5⟩ => ⟨h1, h2, ε', h3, h4, fun i hi v hv => risk_mapOut f (h5 i hi v hv)⟩
theorem risk_mapCell (φ : C → C') : ∀ {q : HPlan C V O} {ε : ℝ}, q.Risk ε → (q.mapCell φ).Risk ε
  | .done _, _, h => h
  | .ask _ _, _, h => fun v => risk_mapCell φ (h v)
  | .seek .., _, ⟨h1, h2, ε', h3, h4, h5⟩ => ⟨h1, h2, ε', h3, h4, fun i hi v hv => risk_mapCell φ (h5 i hi v hv)⟩
theorem risk_ask {c : C} {k : V → HPlan C V O} {ε : ℝ} (h : ∀ v, (k v).Risk ε) : Risk (.ask c k) ε := h
theorem risk_asks {ε : ℝ} : ∀ (cs : List C) {k : List V → HPlan C V O}, (∀ vs, (k vs).Risk ε) → (asks cs k).Risk ε
  | [], _, h => h []
  | _ :: cs, _, h => fun v => risk_asks cs fun vs => h (v :: vs)
end

/-! ## Hashing a whole tree -/

variable [F : Frame] {A : Type}
section
variable {C O : Type} {φ : Cell Srt → C} {tree : Compile.Tree} {rows : ℕ → List Word} {k : (ℕ → ℕ → Dig) → HPlan C Val O}

theorem treePlan_reaches {D : C → Option Val} {depth : ℕ} {a : O} (hr : (treePlan φ tree depth rows k).Reaches D a) :
    ∃ dg, Hashes dg (D ∘ φ) tree rows depth ∧ (k dg).Reaches D a := by
  have go : ∀ (n h : ℕ) (dg : ℕ → ℕ → Dig), (nodesPlan φ tree h n dg k).Reaches D a →
      ∃ dg', (k dg').Reaches D a ∧ (∀ h' ≤ h, dg' h' = dg h') ∧ ∀ h', h ≤ h' → h' < h + n → ∀ j < 2 ^ (h + n - (h' + 1)),
        ∃ u, D (φ (.node (posOf tree (h' + 1) j) (dg' h' (2 * j)) (dg' h' (2 * j + 1)))) = some u ∧ dig u = dg' (h' + 1) j := by
    intro n
    induction n with
    | zero => exact fun h dg hr => ⟨dg, hr, fun _ _ => rfl, fun _ _ _ => by omega⟩
    | succ n ih =>
      intro h dg hr
      obtain ⟨vs, h1, h2⟩ := reaches_asks 0 _ hr
      obtain ⟨dg', a1, a2, a3⟩ := ih _ _ h2
      have low : ∀ h' ≤ h, dg' h' = dg h' := fun h' hh => (a2 h' (by omega)).trans (funext fun _ => if_neg (by omega))
      refine ⟨dg', a1, low, fun h' b1 b2 j hj => ?_⟩
      rcases b1.eq_or_lt with rfl | b1
      · have := h1 j (by simpa [show h + (n + 1) - (h + 1) = n by omega] using hj)
        simp only [List.getElem_map, List.getElem_range] at this
        exact ⟨_, low h le_rfl ▸ this, by rw [a2 _ le_rfl]; exact (if_pos rfl).symm⟩
      · exact a3 h' b1 (by omega) j (by rwa [show h + 1 + n = h + (n + 1) by omega])
  obtain ⟨vs, h1, h2⟩ := reaches_asks 0 _ hr
  obtain ⟨dg, a1, a2, a3⟩ := go depth 0 _ h2
  refine ⟨dg, ⟨fun j hj => ?_, fun h hh j hj => a3 h h.zero_le (by omega) j (by simpa using hj)⟩, a1⟩
  have := h1 j (by simpa using hj)
  simp only [List.getElem_map, List.getElem_range] at this
  exact ⟨_, this, by rw [a2 0 le_rfl]⟩

theorem treePlan_risk {ε : ℝ} {depth : ℕ} (h : ∀ dg, (k dg).Risk ε) : (treePlan φ tree depth rows k).Risk ε := by
  have go : ∀ n h dg, (nodesPlan φ tree h n dg k).Risk ε := fun n => by
    induction n with
    | zero => exact fun _ => h
    | succ n ih => exact fun _ _ => risk_asks _ fun _ => ih _ _
  exact risk_asks _ fun _ => go _ _ _

theorem treePlan_rises {rank : C → ℕ} {depth b n : ℕ} (hd : depth ≤ 32)
    (hl : ∀ j < 2 ^ 32, ∀ r, rank (φ (.leaf tree (leaf j) r)) = b + j)
    (hn : ∀ h < 32, ∀ j < 2 ^ 32, ∀ x y, rank (φ (.node (posOf tree (h + 1) j) x y)) = b + (h + 1) * 2 ^ 32 + j)
    (hk : ∀ dg, Rises rank (k dg) (b + 33 * 2 ^ 32) n) : Rises rank (treePlan φ tree depth rows k) b (2 ^ (depth + 1) + n) := by
  have level : ∀ {e a : ℕ} (f : ℕ → C) {k' : List Val → HPlan C Val O} {n'}, e ≤ 32 → (∀ j < 2 ^ 32, rank (f j) = a + j) →
      (∀ vs, Rises rank (k' vs) (a + 2 ^ 32) n') → Rises rank (asks ((List.range (2 ^ e)).map f) k') a (2 ^ e + n') := by
    intro e a f k' n' he hf hk'
    have hp : 2 ^ e ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos he
    refine (rises_asks _ (List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {x y} hx hy hxy => ?_)) (fun c hc => ?_)
      (Nat.le_add_right _ _) hk').mono le_rfl (by simp)
    · rw [hf x ((List.mem_range.1 hx).trans_le hp), hf y ((List.mem_range.1 hy).trans_le hp)]
      exact Nat.add_lt_add_left hxy _
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have := (List.mem_range.1 hj).trans_le hp
      rw [hf j this]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left this _⟩
  have go : ∀ e h dg, h + e ≤ 32 → Rises rank (nodesPlan φ tree h e dg k) (b + (h + 1) * 2 ^ 32) (2 ^ e + n) := fun e => by
    induction e with
    | zero => exact fun h dg he => (hk dg).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) (by omega)
    | succ e ih =>
      exact fun h dg he => (level _ (by omega) (fun j hj => hn h (by omega) j hj _ _) fun vs =>
        (ih (h + 1) _ (by omega)).mono (le_of_eq (by ring)) le_rfl).mono le_rfl (by rw [pow_succ]; omega)
  exact (level _ hd (fun j hj => hl j hj _) fun vs => (go depth 0 _ (by omega)).mono (by simp) le_rfl).mono le_rfl
    (by rw [pow_succ]; omega)
end

/-! ## The check reads the plan's words back -/

variable {D : Log} {p : Flat3.Plan} {odds : ℕ → ℚ} {k : A → Iop F.Row Unit} {gs' : List ℕ}
  {cont : A → Hst → HPlan (Cell Srt) Val (List Word)}

variable (D p) in
/-- The trees below `c` are in the log, with the prover's rows and digests and the check's roots. -/
def Held (st : Hst) (c : ℕ) : Prop := ∀ i < c, Hashes (st.dgs i) D (F.tree i) (st.rows i) (p.depth i) ∧
  st.roots i = st.dgs i (p.depth i) 0 ∧ ∀ x, (st.rows i x).length = p.width i
variable (D) in
/-- From the transcript `l` and with the words `π` unread, the step ends without refusing. -/
def Parses {B : Type} (a : Act B) (l : Link) (π : List Word) : Prop :=
  ∀ t : Tx, t.link = l → t.rest = π → ∃ u t', Yields D a t u t'

theorem parses_recv {B : Type} {f : List Word → Act B} {l : Link} {w π : List Word} {n : ℕ} (hn : w.length = n)
    (h : Parses D (f w) (l.say w) π) : Parses D (recv n >>= f) l (w ++ π) := fun t hl hr => by
  subst hn hl
  obtain ⟨u, t', y⟩ := h { t with link := t.link.say w, rest := π } rfl rfl
  refine ⟨u, t', yields_bind.2 ⟨w, _, yields_bind.2 ⟨w, _, yields_hint.2 ⟨by rw [hr]; simp, by rw [hr]; simp, rfl⟩,
    yields_bind.2 ⟨(), _, yields_absorb.2 rfl, yields_pure.2 ⟨rfl, ?_⟩⟩⟩, y⟩⟩
  rw [hr, List.drop_left]; rfl
theorem parses_absorb {B : Type} {a : Act B} {l : Link} {w π : List Word} (h : Parses D a (l.say w) π) :
    Parses D (absorb w >>= fun _ => a) l π := fun t hl hr => by
  subst hl
  obtain ⟨u, t', y⟩ := h { t with link := t.link.say w } rfl hr
  exact ⟨u, t', yields_bind.2 ⟨(), _, yields_absorb.2 rfl, y⟩⟩

omit F in
theorem enc_spec {M : Type} {d : Decode M} (h : Function.Surjective d.run) (m : M) :
    (enc d m).length = d.w ∧ d.run (fun i => (enc d m).getD i 0) = m := by
  rw [enc, dif_pos h]
  exact ⟨List.length_ofFn, by rw [ofFn_getD]; exact Function.surjInv_eq h m⟩
omit F in
theorem nonce_length (g i : ℕ) : (nonceOf g i).length = min g 1 := by
  unfold nonceOf; split_ifs with h <;> simp [h]; omega

theorem rows_complete {width : ℕ} {rw : ℕ → List Word} (hw : ∀ x, (rw x).length = width) :
    ∀ (pos : List ℕ) (t : Tx) (rest : List Word), t.rest = pos.flatMap rw ++ rest →
      Yields D (pos.mapM fun x => hint width >>= fun w => pure (x, w)) t (pos.map fun x => (x, rw x)) { t with rest := rest }
  | [], t, rest, hr => yields_mapM_nil.2 ⟨rfl, by rw [← show t.rest = rest from hr]⟩
  | x :: pos, t, rest, hr => by
    rw [List.flatMap_cons, List.append_assoc] at hr
    have h1 : Yields D (hint width >>= fun w => pure (x, w)) t (x, rw x) { t with rest := pos.flatMap rw ++ rest } :=
      yields_bind.2 ⟨rw x, _, yields_hint.2 ⟨by rw [hr]; simp [hw], by rw [hr, List.take_left' (hw x)], rfl⟩,
        yields_pure.2 ⟨rfl, by rw [hr, List.drop_left' (hw x)]⟩⟩
    exact yields_mapM_cons.2 ⟨_, _, _, h1, rows_complete hw pos _ rest rfl, rfl⟩
omit F in
theorem lookup_map (rw : ℕ → List Word) : ∀ {pos : List ℕ} {x : ℕ}, x ∈ pos → (pos.map fun y => (y, rw y)).lookup x = some (rw x)
  | y :: pos, x, h => by
    by_cases e : x = y
    · subst e; simp [List.lookup]
    · rw [List.map_cons, List.lookup, show (x == y) = false by simpa using e, lookup_map rw (List.mem_of_ne_of_mem e h)]

theorem Held.commit {st : Hst} {i : ℕ} (h : Held D p st i) {r dg} (l : Link) {roots : ℕ → Dig}
    (hd : Hashes dg D (F.tree i) r (p.depth i)) (hr : ∀ x, (r x).length = p.width i) (h0 : ∀ j < i, roots j = st.roots j)
    (h1 : roots i = dg (p.depth i) 0) :
    Held D p ⟨l, Function.update st.rows i r, roots, Function.update st.dgs i dg⟩ (i + 1) := fun j hj => by
  rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
  · simp only [Function.update_self]
    exact ⟨hd, h1, hr⟩
  · simp only [Function.update_of_ne hj.ne, h0 j hj]
    exact h j hj

/-- **The honest run.** The interpreter reads back each proof that the plan reaches on the log. -/
theorem hplay_parses {B : Type} {next : A → (ℕ → Dig) → Act B}
    (hc : ∀ a st π r c o, Held D p st c → p.Keeps (k a) r c o → (cont a st).Reaches D π → Parses D (next a st.roots) st.link π) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {st : Hst} {π : List Word} {r c o : ℕ},
      FollowsQ q ss → p.Keeps (andThen q k) r c o → Held D p st c → (hplay p odds k gs' cont q ss gs st).Reaches D π →
      Parses D (playOn p next q ss gs st.roots) st.link π
  | .done none, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | .done (some a), _, _, st, π, r, c, o, _, hK, hI, h => by
    rw [playOn]; exact hc a st π r c o hI hK h
  | .read i n xs f, ss, gs, st, π, r, c, o, hf, hK, hI, h => fun t hl hr => by
    obtain ⟨-, k1, -, k3, hK⟩ := hK
    simp only [hplay] at h
    split_ifs at h with hpos
    · cases h
    obtain ⟨π', h1, rfl⟩ := reaches_mapOut h
    obtain ⟨I1, I3, I4⟩ := hI i k1
    rw [on_read]
    have y1 := rows_complete (D := D) I4 _ t _ (hr.trans (List.append_assoc _ _ _))
    obtain ⟨t2, y2, l2, r2⟩ := climb_complete I1 hpos (Finset.sortedLT_sort _).pairwise (fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 ((mem_sort _).1 hx)
      exact k3 j) { t with rest := path (st.dgs i) 0 ((univ.image xs).sort (· ≤ ·)) (p.depth i) ++ π' } π' rfl
    obtain ⟨u, t', y3⟩ := hplay_parses hc (fq_read hf _) (hK _) hI h1 t2 (l2.trans hl) r2
    rw [← I3] at y2
    rw [show (fun h => F.row i (st.rows i (xs h))) = fun h => F.row i
      (((((univ.image xs).sort (· ≤ ·)).map fun x => (x, st.rows i x)).lookup (xs h)).getD []) from funext fun h => by
        rw [lookup_map _ ((mem_sort _).2 (mem_image_of_mem _ (mem_univ h)))]; rfl] at y3
    exact ⟨u, t', yields_bind.2 ⟨_, _, y1, yields_bind.2 ⟨(), t2, y2, y3⟩⟩⟩
  | .send M f, ss, gs, st, π, r, c, o, hf, hK, hI, h => by
    obtain ⟨d, ss, rfl, hsur, hf⟩ := fq_send hf
    rw [hplay] at h
    split at h
    swap
    · cases h
    rename_i hh
    obtain ⟨π', h1, rfl⟩ := reaches_mapOut h
    obtain ⟨hl, hm⟩ := enc_spec hsur hh.2.choose
    rw [on_send]
    simp only [cast_eq] at h1 ⊢
    refine parses_recv hl ?_
    rw [hm]
    exact hplay_parses (st := st.say _) hc (hf _) (hK _) hI h1
  | .commit i M f, ss, gs, st, π, r, c, o, hf, hK, hI, h => by
    obtain ⟨d, ss, rfl, -, hw, hf⟩ := fq_commit hf
    obtain ⟨rfl, -, -, hK⟩ := hK
    rw [hplay] at h
    split at h
    swap
    · cases h
    rename_i hh
    obtain ⟨dg, full, h1⟩ := treePlan_reaches h
    obtain ⟨π', h5, rfl⟩ := reaches_mapOut h1
    rw [on_commit]
    refine parses_recv (by simp; omega) (hplay_parses (st := ⟨_, _, _, _⟩) hc (hf _) (hK _) (hI.commit _ full hh.2.choose_spec.1
      (fun j hj => Function.update_of_ne hj.ne _ _) ?_) h5)
    refine (Function.update_self _ _ _).trans ?_
    exact funext fun j => by rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  | .chal C μ f, ss, gs, st, π, r, c, o, hf, hK, hI, h => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · cases h
    rw [hplay] at h
    split at h
    swap
    · cases h
    rename_i hh
    obtain ⟨i, -, v, hv, -, h0⟩ := h
    obtain ⟨π', h1, rfl⟩ := reaches_mapOut h0
    have := hplay_parses (st := { st with link := (st.link.say (nonceOf g i)).closed v }) hc (hf _) (hK _) hI h1
    rw [on_chal]
    intro t hl hr
    obtain ⟨u, t', y⟩ := parses_recv (D := D) (l := st.link) (w := nonceOf g i) (π := π') (nonce_length g i)
      (f := fun _ t => .ask t.link.next.last fun u => playOn p next (f (d.pad 208 hh.2 (stream u))) ss gs st.roots
        { t with link := t.link.closed u }) (fun t hl hr => by
          obtain ⟨u, t', y⟩ := this { t with link := t.link.closed v } (by rw [hl]) hr
          exact ⟨u, t', v, hl ▸ hv, y⟩) t hl hr
    obtain ⟨w, s, y1, v', y2, y3⟩ := yields_bind.1 y
    refine ⟨u, t', yields_bind.2 ⟨_, _, yields_bind.2 ⟨w, s, y1, ?_⟩, y3⟩⟩
    show Ends _ (if h : d.w ≤ 208 then _ else _) _
    rw [dif_pos hh.2]
    exact ⟨v', y2, rfl⟩

/-! ## The chance of failure -/

omit F in
/-- The law of a run of draws that the hash's stream gives is the law of the listing. -/
theorem law_dec {C' C : Type} (d : Decode C') (hd : d.w ≤ 208) (e : C' = C) :
    (PMF.uniformOfFintype Val).map (fun v => cast e (d.pad 208 hd (stream v))) =
      (PMF.uniformOfFintype (Fin d.w → Word)).map fun v => cast e (d.run v) := by
  have h1 : StreamProof.Keeps (fun (u : Val) (j : Fin 208) => u (Fin.natAdd 8 j)) := StreamProof.keeps_restrict (Fin.natAdd_injective _ _)
  have h2 : StreamProof.Keeps (fun (u : Fin 208 → Word) (i : Fin d.w) => u (Fin.castLE hd i)) := StreamProof.keeps_restrict (Fin.castLE_injective _)
  have : (fun v : Val => cast e (d.pad 208 hd (stream v))) =
      (fun v => cast e (d.run v)) ∘ (fun (u : Fin 208 → Word) (i : Fin d.w) => u (Fin.castLE hd i)) ∘
        fun (u : Val) (j : Fin 208) => u (Fin.natAdd 8 j) := rfl
  rw [this, ← PMF.map_comp, ← PMF.map_comp, h1, h2]

omit F in
theorem chance_good {C' C : Type} (d : Decode C') (hd : d.w ≤ 208) (e : C' = C) {μ : PMF C}
    (hμ : (PMF.uniformOfFintype (Fin d.w → Word)).map (fun v => cast e (d.run v)) = μ) {S : C → Prop} {δ : ℚ}
    (h : ENNReal.ofReal δ ≤ Pr μ {c | S c}) :
    (δ : ℝ) ≤ Aggregate.chance (do let v ← Common.sample (Common.unif Val); pure (S (cast e (d.pad 208 hd (stream v))))) := by
  rw [Aggregate.Hashed.chance_sample]
  unfold Common.LowBits.chance
  have : (PMF.uniformOfFintype Val).toOuterMeasure {v | S (cast e (d.pad 208 hd (stream v)))} = Pr μ {c | S c} := by
    rw [← hμ, ← law_dec d hd e, Pr, PMF.toOuterMeasure_map_apply]; rfl
  rw [this]
  have fin : Pr μ {c | S c} ≠ ⊤ := by
    rw [Pr]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]; exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq μ.tsum_coe)
  exact (ENNReal.ofReal_le_iff_le_toReal fin).1 h

/-- **The chance of the plan.** Where the strategy survives, the plan fails only by its searches. -/
theorem hplay_risk {ε : ℝ} (hε : 0 ≤ ε) {η : ℕ → ℝ} (h0 : ∀ g, 0 ≤ η g)
    (hc : ∀ a st, SurvQ p (fun _ => True) (k a) st.rows (gs'.map odds) → (cont a st).Risk ε) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {st : Hst}, FollowsQ q ss → AllFit 8192 208 ss →
      gs.length = rounds ss → (∀ g ∈ gs, 0 ≤ odds g ∧ (1 - (odds g : ℝ)) ^ triesOf g ≤ η g) → Lives p odds k gs' q st.rows gs →
      (hplay p odds k gs' cont q ss gs st).Risk ((gs.map η).sum + ε)
  | .done none, _, _, _, _, _, _, _, hs => let ⟨_, _, h, _⟩ := hs; nomatch h
  | .done (some a), ss, gs, st, hf, _, hl, _, hs => by
    obtain rfl : ss = [] := by cases ss <;> exact hf
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa [hplay] using hc a st hs
  | .read i t xs f, ss, gs, st, hf, ha, hl, hk, hs => by
    have hne : (univ.image xs).sort (· ≤ ·) ≠ [] :=
      List.ne_nil_of_mem ((mem_sort _).2 (mem_image_of_mem _ (mem_univ ⟨0, hs.1⟩)))
    simp only [hplay, if_neg hne]
    exact risk_mapOut _ (hplay_risk hε h0 hc (fq_read hf _) ha hl hk hs.2)
  | .send M f, ss, gs, st, hf, ha, hl, hk, hs => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_send hf
    have hh : M = M ∧ ∃ m, Lives p odds k gs' (f m) st.rows gs := ⟨rfl, hs⟩
    rw [hplay, dif_pos hh]
    exact risk_mapOut _ (hplay_risk (st := st.say _) hε h0 hc (hf _) (allFit_cons.1 ha).2 hl hk hh.2.choose_spec)
  | .commit i M f, ss, gs, st, hf, ha, hl, hk, hs => by
    obtain ⟨d, ss, rfl, -, -, hf⟩ := fq_commit hf
    have hh : M = M ∧ ∃ r : ℕ → List Word, (∀ x, (r x).length = p.width i) ∧
        ∀ m, Lives p odds k gs' (f m) (Function.update st.rows i r) gs := ⟨rfl, hs⟩
    rw [hplay, dif_pos hh]
    exact treePlan_risk fun dg => risk_mapOut _
      (hplay_risk (st := ⟨_, _, _, _⟩) hε h0 hc (hf _) (allFit_cons.1 ha).2 hl hk (hh.2.choose_spec.2 _))
  | .chal C μ f, ss, gs, st, hf, ha, hl, hk, hs => by
    obtain ⟨d, ss, rfl, hμ, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · cases hl
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    rw [hplay, dif_pos ⟨rfl, hd⟩]
    obtain ⟨a1, a2⟩ := hk g List.mem_cons_self
    have h2 := chance_good d hd rfl hμ hs
    have h3 : 0 ≤ (gs.map η).sum + ε := add_nonneg (List.sum_nonneg fun x hx => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact h0 g) hε
    have h4 : (1 - (odds g : ℝ)) ^ triesOf g + ((gs.map η).sum + ε) ≤ ((g :: gs).map η).sum + ε := by
      rw [List.map_cons, List.sum_cons]; linarith
    exact ⟨by exact_mod_cast a1, h2, _, h3, h4, fun i hi v hv => risk_mapOut _ (hplay_risk (st := ⟨_, _, _, _⟩) hε h0 hc (hf _) ha
      (Nat.succ.inj hl) (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hv)⟩

/-! ## Fresh cells and the count of calls -/

/-- The index of a tree in the plan, and the least rank that is free in round `r` once `c` trees are hashed. -/
def treeIdx (p : Flat3.Plan) (t : Compile.Tree) : ℕ := ((List.range p.trees).find? (F.tree · = t)).getD 0
omit F in
@[inherit_doc treeIdx]
def base (r c : ℕ) : ℕ := r * 2 ^ 66 + c * 2 ^ 40
/-- **Ranks.** The cells of a tree rise by height and index before the tries of its round, which rise by their last word. -/
def crank (p : Flat3.Plan) (keys : Words Nw → ℕ) : Cell Srt → ℕ
  | .keys l => keys l
  | .leaf t j _ => 2 + base (p.round (treeIdx p t)) (treeIdx p t) + j.val
  | .node q _ _ => 2 + base (p.round (treeIdx p q.tree)) (treeIdx p q.tree) + q.height.val * 2 ^ 32 + q.index.val
  | .round _ n _ m => 2 + base n.val 0 + 2 ^ 65 + (m.1.getLast?.getD 0).val
omit F in
/-- The calls that hash the trees from `c` on. -/
def treesFrom (p : Flat3.Plan) (c : ℕ) : ℕ := ∑ i ∈ Ico c p.trees, 2 ^ (p.depth i + 1)

variable {keys : Words Nw → ℕ}
theorem tree_rises (hp : p.Small) {C O : Type} {φ : Cell Srt → C} {rank : C → ℕ} (hφ : rank ∘ φ = crank p keys) {i : ℕ}
    (hi : i < p.trees) (rows) {f : (ℕ → ℕ → Dig) → HPlan C Val O} {n : ℕ}
    (hk : ∀ dg, Rises rank (f dg) (2 + base (p.round i) i + 2 ^ 38) (treesFrom p (i + 1) + n)) :
    Rises rank (treePlan φ (F.tree i) (p.depth i) rows f) (2 + base (p.round i) i) (treesFrom p i + n) := by
  have e : treeIdx p (F.tree i) = i := by
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1
      ((List.find?_isSome (p := (F.tree · = F.tree i))).2 ⟨i, List.mem_range.2 hi, by simp⟩)
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hj)
    rw [treeIdx, hj, Option.getD_some]
    exact F.apart (by have := hp.1; omega) (by have := hp.1; omega) (by simpa using List.find?_some hj)
  refine (treePlan_rises (rank := rank) (hp.2 i hi).1 (fun j hj r => (congrFun hφ _).trans ?_) (fun h hh j hj x y => (congrFun hφ _).trans ?_)
    fun dg => (hk dg).mono (Nat.add_le_add_left (by norm_num) _) le_rfl).mono le_rfl ?_
  · rw [crank, e, inner_val hj]
  · simp only [crank, posOf, e]
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), inner_val hj]
  · rw [treesFrom, treesFrom, sum_eq_sum_Ico_succ_bot hi, Nat.add_assoc]

theorem say_num (l : Link) (w : List Word) : (l.say w).next.num = l.next.num := by
  rcases l with ⟨cls, _ | ch, val, msg⟩ <;> rfl
theorem rank_try (l : Link) (w : List Word) (hw : (l.msg ++ w).length ≤ Nw) :
    crank p keys (l.say w).next.last = 2 + base l.next.num.val 0 + 2 ^ 65 + ((l.msg ++ w).getLast?.getD 0).val := by
  rcases l with ⟨cls, _ | ch, val, msg⟩ <;>
    exact congrArg (fun m : List Word => _ + (m.getLast?.getD 0).val) (List.take_of_length_le hw)

/-- **The cells of the plan rise,** and its calls are those of its searches and trees. -/
theorem hplay_rises (hp : p.Small) {ss' : List Step} {L n : ℕ} (hL : 8192 ≤ L) (hN : L < Nw)
    (hc : ∀ a st r c o, p.Keeps (k a) r c o → c ≤ p.trees → st.link.next.num.val = r → r + rounds ss' < 2 ^ 16 →
      st.link.msg.length ≤ L → Rises (crank p keys) (cont a st) (2 + base r c) (treesFrom p c + n)) :
    ∀ {q : Iop F.Row A} {ss : List Step} {gs : List ℕ} {st : Hst} {r c o : ℕ},
      FollowsQ q ss → AllFit 8192 208 ss → Single ss → p.Keeps (andThen q k) r c o → c ≤ p.trees → st.link.next.num.val = r →
      r + rounds ss + rounds ss' < 2 ^ 16 → (∀ g ∈ gs, g % 64 ≤ 57) → st.link.msg.length ≤ L → (NoSend ss ∨ st.link.msg = []) →
      Rises (crank p keys) (hplay p odds k gs' cont q ss gs st) (2 + base r c) (treesFrom p c + ((gs.map triesOf).sum + n))
  | .done none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .done (some a), _, _, st, r, c, o, _, _, _, hK, h1, h2, h3, _, h4, _ =>
    (hc a st r c o hK h1 h2 (by omega) h4).mono le_rfl (by omega)
  | .read i t xs f, ss, gs, st, r, c, o, hf, ha, hs, hK, h1, h2, h3, hg, h4, h5 => by
    simp only [hplay]
    split_ifs
    · trivial
    · exact (hplay_rises hp hL hN hc (fq_read hf _) ha hs (hK.2.2.2.2 _) h1 h2 h3 hg h4 h5).mapOut _
  | .send M f, ss, gs, st, r, c, o, hf, ha, hs, hK, h1, h2, h3, hg, h4, h5 => by
    obtain ⟨d, ss, rfl, hsur, hf⟩ := fq_send hf
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    rw [hplay]
    split
    swap
    · trivial
    refine (hplay_rises (st := st.say _) hp hL hN hc (hf _) ha (single_tail hs).1 (hK _) h1 ((congrArg _ (say_num _ _)).trans h2)
      h3 hg ?_ (.inl (single_tail hs).2)).mapOut _
    show (st.link.msg ++ _).length ≤ L
    rw [h5.resolve_left id, List.nil_append, (enc_spec hsur _).1]
    exact le_trans hd hL
  | .commit i M f, ss, gs, st, r, c, o, hf, ha, hs, hK, h1, h2, h3, hg, h4, h5 => by
    obtain ⟨d, ss, rfl, -, hw, hf⟩ := fq_commit hf
    obtain ⟨rfl, k1, rfl, hK⟩ := hK
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    rw [hplay]
    split
    swap
    · trivial
    refine tree_rises hp rfl k1 _ fun dg => ((hplay_rises (st := ⟨_, _, _, _⟩) hp hL hN hc (hf _) ha (single_tail hs).1 (hK _) k1
      ((congrArg _ (say_num _ _)).trans h2) h3 hg ?_ (.inl (single_tail hs).2)).mono (by unfold base; omega) le_rfl).mapOut _
    show (st.link.msg ++ _).length ≤ L
    replace hd : d.w ≤ 8192 := hd
    simp only [h5.resolve_left id, List.nil_append, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  | .chal C μ f, ss, gs, st, r, c, o, hf, ha, hs, hK, h1, h2, h3, hg, h4, _ => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · trivial
    rw [hplay]
    split
    swap
    · trivial
    have ht : triesOf g ≤ 2 ^ 63 := by
      have := hg g List.mem_cons_self
      unfold triesOf; split_ifs
      exacts [by norm_num, Nat.pow_le_pow_right two_pos (by omega)]
    have hc' : c ≤ 241 := h1.trans hp.1
    have h3' : r + (rounds ss + 1) + rounds ss' < 2 ^ 16 := h3
    have rk (i) : crank p keys (st.link.say (nonceOf g i)).next.last =
        2 + base r 0 + 2 ^ 65 + ((st.link.msg ++ nonceOf g i).getLast?.getD 0).val := by
      rw [rank_try _ _ (by rw [List.length_append, nonce_length]; omega), h2]
    refine ⟨fun i _ => by rw [rk]; unfold base; omega, fun i j hij hj => ?_, by simp; omega, fun i hi v =>
      ((hplay_rises (st := ⟨_, _, _, _⟩) hp hL hN hc (hf _) (allFit_cons.1 ha).2 hs (hK _) h1 ?_ (by omega)
        (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (Nat.zero_le _) (.inr rfl)).mono ?_ (by simp; omega)).mapOut _⟩
    · have g0 : g ≠ 0 := fun e => by rw [triesOf, if_pos e] at hj; omega
      rw [rk, rk]
      simp only [nonceOf, if_neg g0, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some,
        Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · show ((st.link.say _).next.num + 1 : Fin (2 ^ 16)).val = _
      rw [say_num, Fin.val_add_one_of_lt (by rw [Fin.lt_def, h2]; simp; omega), h2]
    · have := ((st.link.msg ++ nonceOf g i).getLast?.getD 0).isLt
      rw [rk]; unfold base; omega

end Aggregate.Flat3
