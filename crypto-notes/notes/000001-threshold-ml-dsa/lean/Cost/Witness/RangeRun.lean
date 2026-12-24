import Cost.Witness.RangeKeys
import Cost.Proof.Range.Top
import RangeKeys.Proof.Reaches
/-! # A run of range keys within the caps that reaches the one signer -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Witness
open Classical Common RangeKeys RangeKeys.Progress RangeKeys.Witness Val Finset Function
open ShortLived (rows Row)
open Data (code)
variable {G : Setting}

/-- Sends one request to each listed party, and keeps the replies. -/
def gather (κ : Fin G.U) (x : Ask G) : List (Party G) → Player G (Party G → Option x.Value)
  | [] => pure fun _ => none
  | l :: ls => do let y ← ask κ l x; let u ← gather κ x ls; pure (update u l y)
/-- The value at 0 of a polynomial of degree `f` that agrees with `2f + 1` replies. -/
def decoded (u : Party G → Option (Fin G.D → RangeKeys.Op)) : Fin G.D → RangeKeys.Op := epsilon (Fits fun l => (u l).getD 0)
variable (κ : Fin G.U) (d : Deal G) {r : ℕ} (P : Fin (r + 1) ↪ Party G) (K : Fin G.D ↪ Party G) (σ : G.Γ.Sig)
/-- The rounds after the dealings, from the digests and bodies of the lots. -/
def rounds (a : Rho × Mat) (body : Party G × Lot G → Dig × Cover G) : Player G (Forgery G) := do
  let hs := G.Cᶜ.toList
  let π : Plan G := ⟨{ d with counted := G.Cᶜ, cm := fun j b => (body (j, b)).1 }, r, P, K, ∑ j, (body (K j, d.key (K j))).2.1⟩
  asks κ ((hs ×ˢ hs).map fun x => ⟨x.1, .take x.2, ()⟩)
  let _ ← gather κ (.echoDeal π.deal) hs; let _ ← gather κ .spares hs; let _ ← gather κ (.echoPlan π) hs
  let ko ← gather κ .openKey hs; let _ ← gather κ (.vouch (decoded ko) []) hs
  let _ ← gather κ (.request 0 [] (∑ j, (body (π.place (some 0) j)).2.2)) hs
  let no ← gather κ (.open 0) hs; let z ← gather κ (.answer 0 (decoded no)) hs
  pure ⟨.of a 0, if ∀ l ∉ G.C, z l ≠ none then [1] else [], K, fun _ => σ, [], []⟩
/-- An honest coordinator for one session, one key and the nonce 0, on the lots that `d` names. The corrupt parties are silent. It calls no hash and outputs
no signature, and the terms of its output are one byte if all honest parties gave their shares of the response. -/
def coordinator : Adversary G := fun i => gather κ .deal G.Cᶜ.toList >>= fun u => rounds κ d P K σ i.1 fun e => (u e.1).elim 0 (·.1 e.2)
/-- Four parties of which the last is corrupt, one session and two lots. -/
abbrev four (r : Row) (L : ℕ) : Form := ⟨r, 4, 1, 1, 2, 1, 1, L, {3}, []⟩
def lots (r : Row) (L : ℕ) : Deal (four r L).G := ⟨∅, 0, fun _ => 0, fun _ _ => 1⟩
def makers (r : Row) (L : ℕ) : Fin (four r L).G.D ↪ Party (four r L).G := Fin.castLEEmb (by simp [Setting.D, Setting.f])
def honest (r : Row) (L : ℕ) : Adversary (four r L).G :=
  coordinator (r := 2) 0 (lots r L) (Fin.castLEEmb (by decide : 3 ≤ 4)) (makers r L) Nilas.Witness.blank
/-- At each row this coordinator meets the caps with 36 moves and the rules with no query. With certainty each honest party then holds a key for which it
vouched, a request is held under that key, its challenge is charged, and all shares of the response are given. -/
def Reached : Prop := ∀ r ∈ rows, ∀ L < 2 ^ 16, (four r L).Ok ∧ #(four r L).C ≤ (four r L).G.f ∧ Capped (F := four r L) (honest r L) ⟨36, 2 ^ 30, 0, 2 ^ 20⟩ ∧
  (Rules.counted 0).Bounds Move.isHash (honest r L) ∧ chance (honest r L) (fun e => e.f.terms = [1] ∧ ∃ t, (0, 0) ∈ e.s.heldOn e.a (.of e.a t) [] ∧
    ∀ l ∉ (four r L).C, (e.s.proc 0 l).t = some t ∧ (l, (PK.of e.a t).encode) ∈ e.s.vouched ∧ (e.s.proc 0 l).known 0 ≠ none) = 1

variable {κ} {g : RangeKeys.Witness.Oracles G} {a : Rho × Mat} {sk : Party G → G.Γ.SK}
theorem runs_split {ts ts' : List (Turn G)} : ∀ {s s''}, RangeKeys.Witness.Runs g a κ (ts ++ ts') s s'' → ∃ s', RangeKeys.Witness.Runs g a κ ts s s' ∧ RangeKeys.Witness.Runs g a κ ts' s' s'' := by
  induction ts with
  | nil => exact fun h => ⟨_, .nil _, h⟩
  | cons t ts ih =>
    intro s s'' h
    generalize e : (t :: ts) ++ ts' = l at h
    cases h with
    | nil => cases e
    | cons h₁ h₂ h₃ =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      obtain ⟨s', p, p'⟩ := ih h₃
      exact ⟨s', .cons h₁ h₂ p, p'⟩
theorem sem_gather {x : Ask G} {v : Party G → x.Value} (ls : List (Party G)) : ∀ {s s'}, RangeKeys.Witness.Runs g a κ (ls.map fun l => ⟨l, x, v l⟩) s s' →
    Progress.sem (host a) sk g a.2 (gather κ x ls) s = .pure (fun l => if l ∈ ls then some (v l) else none, s') := by
  induction ls with
  | nil =>
    intro s s' h
    generalize e : List.map _ [] = l at h
    cases h with
    | nil => simp only [List.not_mem_nil, if_false]; rfl
    | cons => cases e
  | cons l ls ih =>
    intro s s' h
    obtain ⟨s₁, p, p'⟩ := runs_split (ts := [_]) h
    have one : Progress.sem (host a) sk g a.2 (ask κ l x) s = .pure (some (v l), s₁) := by
      generalize e : [(⟨l, x, v l⟩ : Turn G)] = m at p
      cases p with
      | nil => cases e
      | cons h₁ h₂ h₃ =>
        obtain ⟨e₁, rfl⟩ := List.cons.inj e
        cases h₃; cases e₁
        exact (sem_step (if_neg h₁)).trans ((fixed_via g (fixed_real g a.2) _).symm.trans h₂)
    rw [gather, sem_then one, sem_then (ih p')]
    refine congrArg (fun u => PMF.pure (u, s')) (funext fun j => ?_)
    by_cases e : j = l <;> simp [e]
theorem decoded_eq {u : Party G → Fin G.D → RangeKeys.Op} {v} (h : Progress.Yields u v) : decoded (fun l => if l ∈ G.Cᶜ.toList then some (u l) else none) = v := by
  have e : (fun l => (if l ∈ G.Cᶜ.toList then some (u l) else none).getD 0) = sent u 0 := funext fun l => by by_cases c : l ∈ G.C <;> simp [sent, c]
  rw [decoded, e]
  exact (h 0).2 _ (epsilon_spec ⟨v, (h 0).1⟩)
attribute [local irreducible] sampleInBall PK.encode in
theorem coordinated {E w} (hG : G.Fit E w) {d : Deal G} {r : ℕ} {P : Fin (r + 1) ↪ Party G} {K : Fin G.D ↪ Party G} (σ : G.Γ.Sig)
    (hd : ∀ i, (d.key i).val < G.ks ∧ (∀ n, G.ks ≤ (d.kept i n).val) ∧ Set.InjOn (d.kept i) (Set.Iio G.ny)) (hP : ∀ i, P i ∉ G.C) (hK : ∀ i, K i ∈ Set.range P)
    (hv : 0 < min G.L ((r + 1) * G.ny / G.D)) (hB : 2402 ≤ G.B) : chance (coordinator κ d P K σ) (fun e => e.f.terms = [1] ∧ ∃ t, (κ, 0) ∈ e.s.heldOn e.a (.of e.a t) [] ∧
      ∀ l ∉ G.C, (e.s.proc κ l).t = some t ∧ (l, G.str (PK.of e.a t) []) ∈ e.s.vouched ∧ (e.s.proc κ l).known 0 ≠ none) = 1 := by
  refine chance_of_at _ fun g => At.any _ fun a => At.any _ fun k => ?_
  let body (e : Party G × Lot G) : Dig × Cover G := if e.1 ∈ G.C then 0 else Progress.cover g a κ e
  let π : Plan G := ⟨{ d with counted := G.Cᶜ, cm := fun j b => (body (j, b)).1 }, r, P, K, ∑ j, (body (K j, d.key (K j))).2.1⟩
  have good (w i) : (π.place w i).1 ∉ G.C := by
    cases w with
    | none => obtain ⟨j, e⟩ := hK i; exact (show K i ∉ G.C from e ▸ hP j)
    | some v => exact hP _
  have at' (w i) : body (π.place w i) = Progress.cover g a κ (π.place w i) := if_neg (good w i)
  have sound (w) : Sound g a κ π w := ⟨⟨fun i => mem_compl.2 (hP i), hK⟩, ⟨by
    have := hG.card_le; have := hG.three
    show G.f + 1 ≤ #G.Cᶜ; rw [card_compl, Fintype.card_fin]; omega, hd⟩, fun i => congrArg Prod.fst (at' w i)⟩
  have mine (w l i) : theirs g κ π w l i = 0 := if_neg (good w i)
  obtain ⟨dealt, spare, ko, s₁, r₁, true₁, y₁, ready, -, fresh⟩ := makesKey G E w hG g a κ π [] (sound _) (fun i _ hi b => congrArg Prod.fst (if_neg hi))
    (by show ∑ j, (body (K j, d.key (K j))).2.1 = _; exact sum_congr rfl fun i _ => by rw [← at' none i]; rfl)
  let H (x : Bytes) : Out := g (.h x)
  let t := image a.2 (total g κ π none)
  let mu := take 64 (H (take 64 (H (PK.of a t).encode) ++ []))
  let ct := take 48 (H (mu ++ w1Encode (ShortLived.steered G.R a.2 (ShortLived.dec (rounded g a κ π 0)))))
  obtain ⟨no, z, s₂, r₂, y₂, -, ready', last⟩ := Progress.answers G E w hG g a κ π s₁ 0 [] mu ct (sampleInBall (H ct)) (sound _) ready hv rfl rfl fun l hl =>
    ⟨congrFun (fresh l hl).2.1 0, congrFun (fresh l hl).2.2 0, fun j =>
      (load_le (v := 0) (o := H ct) (congrArg (update · 0 _) (fresh l hl).2.2) le_rfl j).trans (room_of (by omega))⟩
  have grow := (runs_le r₂).vouched
  simp only [mine, Prod.fst_zero, add_zero] at y₁ y₂
  obtain ⟨_, r₁, p₇⟩ := runs_split r₁; obtain ⟨_, r₁, p₆⟩ := runs_split r₁; obtain ⟨_, r₁, p₅⟩ := runs_split r₁; obtain ⟨_, r₁, p₄⟩ := runs_split r₁
  obtain ⟨_, r₁, p₃⟩ := runs_split r₁; obtain ⟨_, p₁, p₂⟩ := runs_split r₁; obtain ⟨_, r₂, p₁₀⟩ := runs_split r₂; obtain ⟨_, p₈, p₉⟩ := runs_split r₂
  replace p₂ := (List.map_congr_left (f := Progress.taking π.deal) (g := fun x => (⟨x.1, .take x.2, ()⟩ : Turn G)) (l := G.Cᶜ.toList ×ˢ G.Cᶜ.toList) fun x hx =>
    if_neg (mem_compl.1 (mem_toList.1 (List.mem_product.1 hx).2))) ▸ p₂
  have seen : (fun e : Party G × Lot G => ((if e.1 ∈ G.Cᶜ.toList then some (dealt e.1) else none).elim 0 (·.1 e.2) : Dig × Cover G)) = body :=
    funext fun e => by by_cases c : e.1 ∈ G.C <;> simp [body, c, true₁]
  have sum : ∑ j, (body (π.place (some 0) j)).2.2 = ∑ j, (Progress.cover g a κ (π.place (some 0) j)).2.2 := sum_congr rfl fun j _ => congrArg (·.2.2) (at' _ j)
  have run : Progress.sem (host a) (fun i => (k i).2) g a.2 (coordinator κ d P K σ (a, fun i => (k i).1)) .empty = .pure (⟨.of a 0, [1], K, fun _ => σ, [], []⟩, s₂) := by
    rw [coordinator, sem_then (sem_gather _ p₁)]
    refine (congrArg (fun x => Progress.sem _ _ g a.2 (rounds κ d P K σ a x) _) seen).trans ?_
    rw [rounds, sem_then (sem_asks (ok := fun _ => True) (fun _ _ _ _ => rfl) p₂ fun _ _ => trivial), sem_then (sem_gather _ p₃), sem_then (sem_gather _ p₄),
      sem_then (sem_gather _ p₅), sem_then (sem_gather _ p₆), decoded_eq y₁, sem_then (sem_gather _ p₇)]
    refine (congrArg (fun x => Progress.sem _ _ g a.2 (gather κ (.request 0 [] x) _ >>= _) _) sum).trans ?_
    rw [sem_then (sem_gather _ p₈), sem_then (sem_gather _ p₉), decoded_eq y₂, sem_then (sem_gather _ p₁₀), if_pos fun l hl => by simp [hl]]
    rfl
  refine At.bind (P := (· = (⟨.of a 0, [1], K, fun _ => σ, [], []⟩, s₂))) (At.of_eq run rfl) ?_
  rintro _ rfl
  refine At.any _ fun ok => At.pure ⟨rfl, t, ?_, fun l hl => ⟨(ready' l hl).2, grow _ (fresh l hl).1, by rw [last l hl]; simp⟩⟩
  have all : ∀ j ∉ G.C, (s₂.proc κ j).plan = some π ∧ (s₂.proc κ j).req 0 = some ⟨[], mu, ∑ i, (Progress.cover g a κ (π.place (some 0) i)).2.2⟩ := fun j hj =>
    ⟨(ready' j hj).1, by rw [last j hj]; simp⟩
  exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (hv.trans_le (min_le_left _ _))⟩, P 0, π, _, _,
    ⟨(all _ (hP 0)).1, (all _ (hP 0)).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ (hP 0)).2, rfl⟩
section
variable {o : Move G → Bool} {n : ℕ}
theorem calls_gather {x : Ask G} (h : ∀ l, (o (.ask κ l x)).toNat ≤ n) : ∀ ls : List (Party G), (gather κ x ls).Calls o (ls.length * n)
  | [] => trivial
  | l :: ls => Prog.Calls.bind_le ((Prog.Calls.call _).mono (h l)) (fun _ => Prog.Calls.bind (calls_gather h ls) fun _ => Prog.Calls.pure _ 0)
      (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem calls_asks : ∀ ts : List (Turn G), (∀ t ∈ ts, (o (.ask κ t.1 t.2.1)).toNat ≤ n) → (asks κ ts).Calls o (ts.length * n)
  | [], _ => trivial
  | t :: ts, h => Prog.Calls.bind_le ((Prog.Calls.call _).mono (h t List.mem_cons_self)) (fun _ => calls_asks ts fun u hu => h u (List.mem_cons_of_mem _ hu))
      (by rw [List.length_cons, Nat.succ_mul]; omega)
/-- The requests that the coordinator sends. -/
def Sent (d : Deal G) : Ask G → Prop
  | .give .. => False | .echoDeal d' => d'.kept = d.kept | .echoPlan π => π.deal.kept = d.kept | .vouch _ y => y = [] | .request v y _ => v = 0 ∧ y = []
  | .open v | .answer v _ => v = 0 | _ => True
theorem calls_coordinator {d : Deal G} {r} {P : Fin (r + 1) ↪ Party G} {K σ} (h : ∀ l x, Sent d x → (o (.ask κ l x)).toNat ≤ n) (i) :
    (coordinator κ d P K σ i).Calls o ((9 * #G.Cᶜ + #G.Cᶜ * #G.Cᶜ) * n) := by
  have one {x : Ask G} (e : Sent d x) := length_toList G.Cᶜ ▸ calls_gather (fun l => h l x e) G.Cᶜ.toList
  have two := calls_asks (κ := κ) (o := o) (n := n) ((G.Cᶜ.toList ×ˢ G.Cᶜ.toList).map fun x => ⟨x.1, .take x.2, ()⟩) fun t ht => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    exact h _ _ trivial
  rw [List.length_map, List.length_product, length_toList] at two
  refine ((one (by exact trivial)).bind fun _ => two.bind fun _ => (one (by exact rfl)).bind fun _ => (one (by exact trivial)).bind fun _ => (one (by exact rfl)).bind fun _ =>
    (one (by exact trivial)).bind fun _ => (one (by exact rfl)).bind fun _ => (one (by exact ⟨rfl, rfl⟩)).bind fun _ => (one (by exact rfl)).bind fun _ =>
    (one (by exact rfl)).bind fun _ => Prog.Calls.pure _ 0).mono (le_of_eq (by ring))
end
theorem leaves_coordinator {d : Deal G} {r} {P : Fin (r + 1) ↪ Party G} {K σ} (i) : Leaves (fun f => ∃ y, y.length ≤ 1 ∧ f = ⟨.of i.1 0, y, K, fun _ => σ, [], []⟩) (coordinator κ d P K σ i) := by
  unfold coordinator rounds
  iterate 10 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  exact ⟨_, by split_ifs <;> simp, rfl⟩
theorem reached : Reached := fun r hr L hL => by
  have one : ∀ r ∈ rows, 1 ≤ r.cap ∧ 2402 ≤ r.B := by decide +kernel
  have ok : (four r L).Ok := ⟨hr, (by decide : 1 ≤ 4), (by decide : 4 ≤ 128), (by decide : 1 < 2 ^ 64), (one r hr).1, (by decide : 2 ≤ 2 ^ 13), (by decide : 1 ≤ 2 ^ 13),
    (by decide : 1 < 2 ^ 13), hL, Nat.zero_le _⟩
  have D : (four r L).G.D = 2 := by simp [Setting.D, Setting.f]
  have few : #(four r L).C ≤ (four r L).G.f := by simp [Setting.f]
  have three : #(four r L).G.Cᶜ = 3 := (by decide : #({3} : Finset (Fin 4))ᶜ = 3)
  obtain ⟨E, hG⟩ := fit_of ok few
  refine ⟨ok, few, ⟨⟨fun i => ?_, fun i => leaves_wider (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) (leaves_coordinator i)⟩, fun i => ⟨?_, leaves_wider ?_ (leaves_coordinator i)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 0 fun i => ?_, ?_⟩
  · exact ((calls_coordinator (n := 1) (fun _ _ _ => le_rfl) i).mono (by rw [three])).law
  · refine ((calls_coordinator (n := 0) (fun l x h => ?_) i).mono (Nat.mul_zero _).le).law
    obtain ⟨a₁, a₂, a₃, a₄⟩ := admits _ ok 0 l
    have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
    have small (v : Val) (j : ℕ) (h : j < 2 ^ 4) (e : v.size ≤ 8) : (pair (num 2) (pair (code (0 : Fin 1)) (pair (code l) (pair (num j) v)))).size ≤ 2 ^ 30 := by
      have := Nat.size_le.2 h; have : (code l).size ≤ 3 := Nilas.size_nat (k := 2) l.isLt
      have : (code (0 : Fin 1)).size = 1 := rfl
      simp only [Val.size, show Nat.size 2 = 2 by decide]; omega
    have key : (code (.ask 0 l x : Move (four r L).G)).size ≤ 2 ^ 30 ∧ Neat (.ask 0 l x : Move (four r L).G) := by
      cases x with
      | deal => exact ⟨small _ 0 (by decide) (by decide), trivial⟩
      | take j => exact ⟨small (code j) 1 (by decide) ((Nilas.size_nat (k := 2) j.isLt).trans (by decide)), trivial⟩
      | give j cm => exact h.elim
      | echoDeal d => exact ⟨a₁ d, fun j m _ => by rw [show d.kept = _ from h]; rfl⟩
      | spares => exact ⟨small _ 4 (by decide) (by decide), trivial⟩
      | echoPlan π => exact ⟨a₂ π, fun j m _ => by rw [show π.deal.kept = _ from h]; rfl⟩
      | openKey => exact ⟨small _ 6 (by decide) (by decide), trivial⟩
      | vouch ops y => obtain rfl : y = [] := h; exact ⟨(a₃ ops []).trans ((Nat.add_le_add_right n _).trans (by decide)), trivial⟩
      | request v y s => obtain ⟨rfl, rfl⟩ : v = 0 ∧ y = [] := h; exact ⟨((a₄ 0 (by decide)).1 [] s).trans ((Nat.add_le_add_right n _).trans (by decide)), trivial⟩
      | «open» v => obtain rfl : v = 0 := h; exact ⟨small (num 0) 9 (by decide) (by decide), trivial⟩
      | answer v ops => obtain rfl : v = 0 := h; exact ⟨((a₄ 0 (by decide)).2 ops).trans (by decide), trivial⟩
    exact (congrArg Bool.toNat (Bool.and_eq_false_iff.2 (.inr (decide_eq_false (not_or.2 ⟨not_lt.2 key.1, not_not.2 key.2⟩))))).le
  · rintro _ ⟨y, hy, rfl⟩
    have b := Nilas.Witness.size_sig (s := Nilas.Witness.blank) (Nat.zero_le _); have d := Ladder.size_mat i.1.2
    have e : (code i.1.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
    have f : (code (high 0)).size ≤ 20000 := (Small.out (high 0)).trans (by decide +kernel)
    have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
    have n' : (code y).size ≤ 10 := by rw [bytes_size]; omega
    have k : (code (makers r L : _ → Fin 4)).size ≤ 9 := (Nilas.size_fn (b := 3) (f := (makers r L : _ → Fin 4)) fun j => Nilas.size_nat (k := 2) (makers r L j).isLt).trans (by rw [D])
    have v : (code (fun _ : Fin (four r L).G.D => Nilas.Witness.blank)).size ≤ 80003 := (Nilas.size_fn (b := 40000) fun _ => b).trans (by rw [D])
    have l : (code ([] : List Sig)).size = 1 := rfl
    have all (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Val) : (pair (pair x₁ (pair x₂ x₃)) (pair x₄ (pair x₅ (pair x₆ (pair x₇ x₈))))).size =
      x₁.size + x₂.size + x₃.size + x₄.size + x₅.size + x₆.size + x₇.size + x₈.size + 7 := by simp only [Val.size]; omega
    exact (all (code i.1.1) (code i.1.2) (code (high 0)) (code y) (code (makers r L : _ → Fin 4)) (code (fun _ : Fin (four r L).G.D => Nilas.Witness.blank))
      (code ([] : Bytes)) (code ([] : List Sig))).trans_le (show _ ≤ 2 ^ 20 by omega)
  · exact ((calls_coordinator (n := 0) (fun _ _ _ => le_rfl) i).mono (Nat.mul_zero _).le).law
  · have := coordinated (κ := 0) (d := lots r L) (r := 2) (P := Fin.castLEEmb (by decide : 3 ≤ 4)) (K := makers r L) hG Nilas.Witness.blank (fun _ => ⟨Nat.one_pos, fun _ => le_rfl, fun a (ha : a < 1) b (hb : b < 1) _ => by omega⟩)
      (by decide : ∀ i : Fin 3, Fin.castLE (by decide : 3 ≤ 4) i ∉ ({3} : Finset (Fin 4))) (fun i => ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩) (by rw [D]; exact (by decide : 0 < min 1 ((2 + 1) * 1 / 2))) (one r hr).2
    simp only [List.nil_append, List.append_nil] at this; exact this
end Cost.Range.Witness
