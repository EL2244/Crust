import MoulinHelped.Witness.ResharingOnBytes.All
import MoulinHelped.Witness.ResharingOnBytes.Gate
import MoulinHelped.Witness.SigningOnBytes.Keyed
open Moulin.Proof MoulinHelped.Approvals.Wit.Pass
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.Walk (cut_eq heard_eq shape mem_act)
open MoulinHelped.Witness (walkLog walkLog_append)
variable {rid : Dig}

theorem key_is {g T B rid wd key v} (K : KeyRun g T B rid wd key v) : key.rho = rhoIn tK (listOf tK (at' tK 24) (B 24)) ∧
    key.t = Moulin.Proof.reduced fun c => (coeffs tK (listOf tK (at' tK 26) (B 26)) (c % 2) (c / 2)).1 := by
  obtain ⟨κ, A, q, -, -, -, ll, st⟩ := K
  have u : Walk.st 0 ∈ act tK := by rw [act_key]; decide
  obtain ⟨l0, ll⟩ := ll _ u
  let r (n) := heard tK (at' tK n) (B n) (fun _ => []) [] none
  choose m k a _ b using fun n : Fin 8 => ll n n.2.le
  let γ (n : Fin 8) : Broadcast Tri × (Sit → MoulinMajority.Vals) := (r (23 + n), if (m n).spread then handOf tK (at' tK (23 + n)) (B (23 + n)) (Walk.st 0) false
    else listOf tK (at' tK (23 + n)) (B (23 + n)))
  have step (n : Fin 8) (l) (u : walkLog g (Run.Sign.kq tK (Walk.st 0) rid) l = (A n (Walk.st 0), q n (Walk.st 0))) :
      walkLog g (Run.Sign.kq tK (Walk.st 0) rid) (l ++ [γ n]) = (A (n + 1) (Walk.st 0), q (n + 1) (Walk.st 0)) := by
    rw [walkLog_append, u]; dsimp only; rw [a n]; exact (b n n.2).2 _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have w1 := step 0 [] l0
  have w2 := step 1 _ w1
  have w3 := step 2 _ w2
  have w4 := step 3 _ w3
  obtain ⟨sh, e, -⟩ := (st _ u).2
  have go {P} (n : Fin 8) (u : Run.Sign.Only P (q n (Walk.st 0))) :
      Run.Sign.Only P (q (n + 1) (Walk.st 0)) ∧ ∀ x ∈ Run.Sign.stores' (A (n + 1) (Walk.st 0)), P x.1 := by
    rw [a n] at u
    have := Run.Sign.Only.served g (u (γ n).1 (γ n).2)
    erw [(b n n.2).2 _ ⟨rfl, rfl, rfl, rfl, rfl⟩] at this
    exact this
  have k4 := Run.Sign.keyed g tK (Walk.st 0) rid (γ 0) (γ 1) (γ 2) (γ 3)
  rw [show [γ 0, γ 1, γ 2, γ 3] = [] ++ [γ 0] ++ [γ 1] ++ [γ 2] ++ [γ 3] from rfl, w4] at k4
  have ky := (go 7 (go 6 (go 5 (go 4 k4).1).1).1).2 (key, sh) (by show _ ∈ stores (A 8 (Walk.st 0)); rw [e]; exact List.mem_singleton.2 rfl)
  have p1 := Run.Sign.plain1 g _ _ rid _ ((congrArg Prod.snd w1).trans (a 1))
  have p3 := Run.Sign.plain3 g _ _ rid _ _ _ ((congrArg Prod.snd w3).trans (a 3))
  simp only [γ, p1, p3, Bool.false_eq_true, if_false] at ky
  exact ky
theorem fitted_key {τ : Trace Tri} {j n} {B : Sit → Message Tri} {ν ct} (u : j ∈ act tK) (s : τ.party = j) (e : τ.n = n + 2) (hν : ∀ i, (ν i).length = 64) :
    τ.fitted (commonOf tK (at' tK (n + 2)) B ν) (privateOf tK (at' tK (n + 2)) B ct j) = coeffs tK (listOf tK (at' tK (n + 2)) B) := by
  have S := shape (t := tK) (.inl rfl)
  let l : Link Tri := { party := j, task := tK, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n + 2 }
  have c := cut_eq (l := l) (t := tK) (F := at' tK (n + 2)) (b := B) (ν := ν) (ct := ct) rfl rfl hν fun _ _ _ m _ => ((S.late _ _ m).2 _ _ rfl).elim
  have r := heard_eq (l := l) (w := { pk := fun _ => [] }) (t := tK) (F := at' tK (n + 2)) (b := B) (ν := ν) (ct := ct) (i := j)
    (first := none) rfl rfl ⟨by simp [l], fun m => (S.late _ _ m).1 rfl⟩ rfl
  rw [fitted_eq (l := l) (ρ := 0) rfl s (mem_filter.1 (show j ∈ Tri.members 0 from act_key ▸ u)).2 e rfl c, r]; rfl
theorem first_common {t : Task Tri} (k : Kind t) {B ν} (hν : ∀ i, (ν i).length = 64) : let a := commonOf t (at' t 0) B ν
    pieces (.replicate (a.length / 64) 64) a = (t.partyList ++ t.receiverList).map ν := by
  intro a
  have e : a = ((t.partyList ++ t.receiverList).map ν).flatten := by
    rcases k with rfl | ⟨key, -, rfl⟩ <;> simp only [a, commonOf, at'] <;> simp [Task.rounds, List.flatMap_def]
  have : a.length / 64 = (t.partyList ++ t.receiverList).length := by
    rw [e, List.length_flatten, List.map_map, show List.length ∘ ν = fun _ => 64 from funext hν]; simp [← Nat.add_mul]
  rw [this, e]
  exact pieces_flatten _ _ (by rw [List.forall₂_map_right_iff, ← List.map_const', List.forall₂_map_left_iff]; simp [hν])

structure Seen where (c : ℕ) (parts : List Bytes) (mk' : Bool) (jn : Sit → Bool) (r₀ R : Report) (st : ℕ)
variable (rid) (E : Seen)
structure Tr (j : Sit) (n : ℕ) (τ : Trace Tri) : Prop where
  (live : τ.live) (seat : τ.party = j) (parts : τ.parts = E.parts) (n' : τ.n = n) (dg : n ≠ 0 → τ.digest = dgm rid (E.c + n)) (makes : τ.makes = E.mk')
  (joins : τ.joins = E.jn j) (new : τ.new = E.R.committee) (r : if E.mk' then τ.r.name = [] ∧ (25 ≤ n → τ.r.rho = E.R.rho) ∧ (27 ≤ n → τ.r.t = E.R.t) else τ.r = E.r₀)
variable {rid E}
theorem Tr.next {j n τ a b} (T : Tr rid E j n τ) (first : n = 0 → hashOf (table2 rid) "rid" (E.parts ++ pieces (.replicate (a.length / 64) 64) a) = dgm rid E.c)
    (rho : E.mk' → n = 24 → rhoOf (fun l => (τ.fitted a b 0 l).1) = E.R.rho)
    (lst : E.mk' → n = 26 → (Moulin.Proof.reduced fun x => (τ.fitted a b (x % 2) (x / 2)).1) = E.R.t) :
    Tr rid E j (n + 1) (τ.next (table2 rid) a b) ∧ ∀ x ∈ τ.inputs (table2 rid) a, x = viewIn rid (E.c + n) a ∨
      n = 0 ∧ x = encode (label "rid" :: (E.parts ++ pieces (.replicate (a.length / 64) 64) a)) := by
  have D : (if τ.n = 0 then hashOf (table2 rid) "rid" (τ.parts ++ pieces (.replicate (a.length / 64) 64) a) else τ.digest) = dgm rid (E.c + n) := by
    rw [T.n', T.parts]; split_ifs with u
    exacts [u ▸ first u, T.dg u]
  refine ⟨⟨T.live, T.seat, T.parts, congrArg (· + 1) T.n', fun _ => (congrArg (hashOf _ "view" [·, a]) D).trans (view_dgm ..), T.makes, T.joins, T.new, ?_⟩,
    fun x m => ?_⟩
  · have r := T.r
    split_ifs at r ⊢ with u
    · simp only [Trace.next, T.makes, u, T.n', true_and]
      split_ifs with e e'
      exacts [⟨r.1, fun _ => rho u e, fun _ => by omega⟩, ⟨r.1, fun _ => r.2.1 (by omega), fun _ => lst u e'⟩,
        ⟨r.1, fun _ => r.2.1 (by omega), fun _ => r.2.2 (by omega)⟩]
    · rw [next_r (T.makes ▸ u), r]
  · simp only [Trace.inputs] at m
    split_ifs at m D with u <;> simp only [List.mem_cons, List.not_mem_nil, or_false, D, T.parts] at m
    · rw [T.parts] at D; rw [D] at m; exact m.imp id fun e => ⟨T.n' ▸ u, e⟩
    · exact .inl m
variable (rid E) (S : Sc) (cl : Sit → ℕ) (K : Bytes → Prop) (d₀ : Hosts Tri)
structure Lay (n : ℕ) (D : Finset Sit) (d : Hosts Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (traces : ∀ j ∈ act S.t, ∃ τ ∈ d.traces[cl j]?, Tr rid E j (S.lv n D j) τ)
  (same : d.committees = d₀.committees ∧ d.grants = d₀.grants ∧ d.spent = d₀.spent ∧ d.traces.length = d₀.traces.length ∧ d₀.disk ⊆ d.disk)
  disk : ∀ e ∈ d.disk, e ∈ d₀.disk ∨ e.2 = E.R ∧ e.1 ∈ act S.t ∧ E.st < S.lv n D e.1
  full : ∀ j ∈ act S.t, E.jn j → E.st < S.lv n D j → (j, E.R) ∈ d.disk
variable {rid E S cl K d₀}
theorem Lay.congr {n n' D D' d} (u : ∀ j ∈ act S.t, S.lv n' D' j = S.lv n D j) (g : Lay rid E S cl K d₀ n D d) : Lay rid E S cl K d₀ n' D' d :=
  ⟨g.seen, fun j m => u j m ▸ g.traces j m, g.same, fun e m => (g.disk e m).imp id fun ⟨a, b, c⟩ => ⟨a, b, u _ b ▸ c⟩, fun j m => u j m ▸ g.full j m⟩
theorem Lay.skip {n D j d} (u : j ∉ act S.t ∨ passAt S.t + S.N j ≤ n) (g : Lay rid E S cl K d₀ n D d) : Lay rid E S cl K d₀ n (insert j D) d :=
  g.congr fun x hx => u.elim (fun v => lv_other fun e : x = j => v (e ▸ hx)) (lv_rest · x)
theorem Lay.step {L : Low2 Below S.g (table2 rid)} {tab} (sd : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support)
    {ν ct n D j d z z' y} (task : Kind S.t) (hν : ∀ i, (ν i).length = 64) (apart : Set.InjOn cl (act S.t)) (rid' : ridOf S.t ν (table2 rid) E.parts = dgm rid E.c)
    (st : E.st = if E.mk' then 30 else 7) (base : ∀ e ∈ d₀.disk, e.2.committee ≠ E.R.committee) (name : E.R.name = dgm rid (E.c + E.st + 1))
    (key : if E.mk' then S.t = tK ∧ E.R.origin = [] ∧ E.R.rho = rhoIn tK (listOf tK (at' tK 24) (S.B 24)) ∧
      E.R.t = Moulin.Proof.reduced fun x => (coeffs tK (listOf tK (at' tK 26) (S.B 26)) (x % 2) (x / 2)).1 else E.R.rho = E.r₀.rho ∧ E.R.t = E.r₀.t ∧ E.R.origin = E.r₀.name)
    (known : K (encode (label "rid" :: (E.parts ++ (S.t.partyList ++ S.t.receiverList).map ν))) ∧ K (keyIn S.g (table2 rid) E.R) ∧ K (imageIn S.g E.R) ∧
      K (viewIn rid (E.c + n) (commonOf S.t (at' S.t n) (S.B n) ν)))
    (hj' : j ∈ act S.t) (u : n < passAt S.t + S.N j) (hj : j ∉ D) (r : Rch tab d z) (g : Lay rid E S cl K d₀ n D d)
    (mv : L.Makes (move ν ct cl S n j) z (some y) z') (ny : E.jn j → n = E.st → 1 < y.length) :
    ∃ d', Rch tab d' z' ∧ Lay rid E S cl K d₀ n (insert j D) d' := by
  obtain ⟨τ, hτ, T⟩ := g.traces j hj'
  have l0 : S.lv n D j = n := by rw [Sc.lv, lvl_out hj]; omega
  have l1 : S.lv n (insert j D) j = n + 1 := by rw [Sc.lv, lvl_self]; omega
  rw [l0] at T
  have sto : τ.stores ↔ E.jn j ∧ n = E.st := by rw [Trace.stores, T.makes, T.joins, T.n', st]
  have free : τ.stores → d.read kit (kit.host τ.party) τ.new = none := fun s => List.find?_eq_none.2 fun e me v => by
    have v := of_decide_eq_true v
    rcases g.disk e me with a | a
    · exact base e a (v.2.trans T.new)
    · have := a.2.2; rw [show e.1 = j from v.1.trans T.seat, l0] at this; have := (sto.1 s).2; omega
  have r' := gate_reply sd r hτ T.live free mv
  have lt := (List.getElem?_eq_some_iff.1 hτ).1
  have fit (i) (v : E.mk') (e : n = i + 2) : τ.fitted (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) =
      coeffs tK (listOf tK (at' tK n) (S.B n)) := by
    rw [if_pos v] at key; rw [key.1, e]; exact fitted_key (key.1 ▸ hj') T.seat (T.n'.trans e) hν
  obtain ⟨T', ins⟩ := T.next (a := commonOf S.t (at' S.t n) (S.B n) ν) (b := privateOf S.t (at' S.t n) (S.B n) ct j)
    (fun n0 => by subst n0; rw [first_common task hν]; exact rid') (fun v e => by rw [fit 22 v e, ((if_pos v).mp key).2.2.1, e]; rfl)
    fun v e => by rw [fit 24 v e, ((if_pos v).mp key).2.2.2, e]
  have ins : ∀ x ∈ τ.inputs (table2 rid) (commonOf S.t (at' S.t n) (S.B n) ν) ++ d.seen, K x := fun x m => (List.mem_append.1 m).elim (fun m => by
    rcases ins x m with rfl | ⟨rfl, rfl⟩
    exacts [known.2.2.2, by rw [first_common task hν]; exact known.1]) (g.seen x)
  generalize hτ' : τ.next (table2 rid) (commonOf S.t (at' S.t n) (S.B n) ν) (privateOf S.t (at' S.t n) (S.B n) ct j) = τ' at T'
  have tr (i) (hi : i ∈ act S.t) : ∃ x ∈ (d.traces.set (cl j) τ')[cl i]?, Tr rid E i (S.lv n (insert j D) i) x := by
    by_cases e : i = j
    · subst e; exact ⟨_, List.getElem?_set_self lt, l1 ▸ T'⟩
    · rw [List.getElem?_set_ne fun c => e (apart hj' hi c).symm, lv_other e]; exact g.traces i hi
  have old (e) (m : e ∈ d.disk) : e ∈ d₀.disk ∨ e.2 = E.R ∧ e.1 ∈ act S.t ∧ E.st < S.lv n (insert j D) e.1 := (g.disk e m).imp id fun v => ⟨v.1, v.2.1, by
    have := v.2.2; by_cases c : e.1 = j
    · rw [c] at this ⊢; omega
    · rwa [lv_other c]⟩
  refine ⟨_, r', ?_⟩
  by_cases s : E.jn j ∧ n = E.st
  · rw [Held.replied, if_pos (by simp [sto, s, ny s.1 s.2])]
    simp only [hτ']
    have kr : τ'.r.rho = E.R.rho ∧ τ'.r.t = E.R.t ∧ τ'.r.name = E.R.origin := by
      have := T'.r
      split_ifs at this key st with v
      exacts [⟨this.2.1 (by omega), this.2.2 (by omega), this.1.trans key.2.1.symm⟩, this ▸ ⟨key.1.symm, key.2.1.symm, key.2.2.symm⟩]
    have er : (⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩ : Report) = E.R := by
      rw [kr.1, kr.2.1, kr.2.2, T'.dg (by omega), T.new, s.2, ← add_assoc, ← name]
    rw [er, T.seat]
    refine ⟨fun x m => ?_, tr, ⟨g.same.1, g.same.2.1, g.same.2.2.1, by simp [Hosts.saw, g.same.2.2.2.1], fun _ m => List.mem_cons_of_mem _ (g.same.2.2.2.2 m)⟩,
      fun e m => ?_, fun i hi a b => ?_⟩
    · simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
      rcases m with rfl | rfl | m
      · simpa only [keyIn, kr.1, kr.2.1] using known.2.1
      · simpa only [imageIn, kr.1, kr.2.1] using known.2.2.1
      · exact ins x m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [.inr ⟨rfl, hj', by rw [l1]; omega⟩, old e m]
    · by_cases e' : i = j
      · subst e'; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g.full i hi a (lv_other e' ▸ b))
  · rw [Held.replied, if_neg (by simp only [sto, decide_eq_true_eq]; exact fun c => s c.1)]
    simp only [hτ']
    refine ⟨ins, tr, ⟨g.same.1, g.same.2.1, g.same.2.2.1, by simp [g.same.2.2.2.1], g.same.2.2.2.2⟩, old, fun i hi a b => g.full i hi a ?_⟩
    by_cases e' : i = j
    · subst e'; rw [l1] at b; rw [l0]; by_contra v; exact s ⟨a, by omega⟩
    · rwa [lv_other e'] at b
end MoulinHelped.ByteMove.Hand
