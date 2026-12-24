import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandLap
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandPlan
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.Spec
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Top
import MoulinMajority.Adaptive.OnBytes.Witness.Always
import MoulinMajority.Witness.ResharingOnBytes.All
/-! # A key generation and a resharing on the wire with falls -/
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Carried
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte
open MoulinMajority.Approvals (hashOf keyOf encode_head label_short hashOf_length)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Hand.Walk
open MoulinMajority.Adaptive.OnBytes.Witness (Reached answers_of_walk)
open MoulinMajority.Adaptive.OnBytes.Witness.Run (Plainly still_answer walk_of forall₂_get)
open MoulinMajority.Adaptive.OnBytes.Witness.Runs (WiresTied Keep Rel MoveRel Reshares kindByte upT)
open MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand (six Machine phase nonceAt)

abbrev kit' := MoulinMajority.Adaptive.OnBytes.Witness.Runs.Hand.kit
alias path_snoc := MoulinMajority.Adaptive.OnBytes.Witness.Run.path_snoc
theorem kit_ok : kit'.Ok := ⟨(MoulinMajority.Adaptive.tie_ok (G := six) (C := ∅)).2 (Witness.trio_ok 2), by decide, fun _ => rfl, Wit.plain_ok.2.2.2⟩
theorem six_sized : ∀ M ≤ 2 ^ 72, MoulinMajority.Adaptive.Sized six (MoulinMajority.Adaptive.OnBytes.moves kit' M) := fun M hM => by
  refine ⟨kit_ok.1, by decide, by decide, by decide, ?_⟩
  have : (univ.sup fun h => #(kit'.places h)) ≤ 6 := Finset.sup_le fun h _ => (card_le_univ _).trans (by simp)
  unfold MoulinMajority.Adaptive.OnBytes.moves
  calc _ ≤ (2 ^ 17 + 6) * (2 ^ 72 + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 2 ^ 90 := by norm_num
set_option exponentiation.threshold 3000 in
theorem read_back {l p : List Bytes} (h : ∀ x ∈ l, x.length ≤ 64) (n : l.length ≤ 8) (e : decodeParts (encode l) = some p) : p = l := by
  rw [decode_encode _ ((encode_length_le _ fun x m => small_lt (by have := h x m; omega)).trans_lt (lt_of_le_of_lt
    (List.sum_le_card_nsmul _ 320 fun y m => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m; have := h x mx; omega) (by
      simp only [List.length_map, smul_eq_mul]; exact lt_of_lt_of_le (show _ < 2 ^ 12 by omega) (Nat.pow_le_pow_right (by decide) (by decide)))))] at e
  exact (Option.some.inj e).symm
theorem read_key {y p} (h : y.length = 64) (e : decodeParts (encode (keyTask y)) = some p) : p = keyTask y :=
  read_back (by simp [keyTask, h, version, text, counted, le]) (by simp [keyTask]) e
theorem read_hand {a b c d p} (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64) (hd : d.length = 64)
    (e : decodeParts (encode (handTask a b c d)) = some p) : p = handTask a b c d :=
  read_back (by simp [handTask, ha, hb, hc, hd, version, text]) (by simp [handTask]) e
theorem as_sent {t : Task Tri} (kd : Kind t) {S : Sc} {ν B h parts j f} {l : Link Tri} {w : Wires Tri} {lk : Sit → Link Tri} {x}
    (wt : Waits t ν B h parts j 0 l) (hν : ∀ i, (ν i).length = 64) (mt : Mates ν (fun j i => ((lk j).sent i).1) f { S with t := t } w)
    (q : ∀ b ∈ w.links, b.nonce = ν b.party → b.parts = parts ∧ b.sent = (lk b.party).sent)
    (cx : l.cut (commonOf t (at' t 0) (B 0) ν) (privateOf t (at' t 0) (B 0) (fun j i => ((lk j).sent i).1) j) = some x) :
    ∀ z ∈ x.ps, ∃ b' ∈ x.peerLink w z.1.2, b'.parts = l.parts ∧ (b'.sent l.party).1 = z.2 := by
  obtain ⟨rfl, tk, pa, n0, a0, -⟩ := wt
  have sh := shape kd
  have fl : l.fields = at' t 0 := by simp only [Link.fields, a0, if_true, tk, n0, at']
  rw [cut_eq tk fl hν fun a a' i m u => by
    obtain ⟨_, _, -, v⟩ := mt.1 i (sh.caps _ m _ _ u).1; exact v _ ⟨_, m, u⟩] at cx
  cases cx
  intro z mz
  obtain ⟨m, u, e⟩ := mem_ps.1 mz
  obtain ⟨ai, a, a', k⟩ := sh.caps _ m _ _ u
  obtain ⟨b, hb, -⟩ := mt.1 _ ai
  have by' : (cutOf t (at' t 0) (B 0) ν (fun j i => ((lk j).sent i).1) l.party).bytes z.1.2 = ν z.1.2 := by
    rw [Cut.bytes, (listed_first sh.first _ _).1, if_pos ai]; rfl
  replace hb := Option.mem_def.1 hb
  have hp := List.find?_some hb
  replace hp := of_decide_eq_true hp
  obtain ⟨q₁, q₂⟩ := q b (List.mem_of_find?_eq_some hb) (by rw [hp.1, hp.2])
  refine ⟨b, by rw [Cut.peerLink, by']; exact hb, q₁.trans pa.symm, ?_⟩
  rw [e, k, q₂, hp.1]; rfl
theorem reshares_of (W : WiresTied) (machine2 : Machine) : Reshares := by
  obtain ⟨g, T, B, rid, wd, key, v, K⟩ := keyValues
  obtain ⟨κ, A, q, p, ok₁⟩ := key_ok K
  obtain ⟨-, -, -, ⟨pl, -⟩, wide, home, -⟩ := K
  let rid₂ : Dig := fun i => rid i + 1
  let h := hashing rid rid₂
  obtain ⟨σ, tab, L, act', mover, low, M⟩ := machine2 g T rid rid₂ wd h pl wide (by simp [List.ofFn_succ, rid₂])
  obtain ⟨pk : Sit → Bytes, m₀, f₀, ky, c₀, r₀⟩ := M.first
  let Got (Q : Keep six) (w : Wires Tri) (m : σ) : Prop := ∃ w', Rel Q w w' ∧ MoulinMajority.Adaptive.OnBytes.Witness.Reached kit' tab pk ((w', (low m).1), (low m).2)
  have sd {Q x y x' y' w m w₁ m₁} (r : MoveRel (G := six) Q (· = nonceAt (phase (L.core m))) w x y x' y') (p : Plainly x') (a : Got Q w m)
      (t : L.Makes x (w, m) y (w₁, m₁)) : Got Q w₁ m₁ ∧ ((∃ j d, x = .start j d) → phase (L.core m₁) = phase (L.core m)) := by
    obtain ⟨w', rel, s₀, l, b, e⟩ := a
    obtain ⟨w₁', t', rel', kd⟩ := W six σ L.act act' mover _ _ M.tied Wit.plainKem 30 univ 128 Q x y x' y' w m w₁ m₁ w' r rel t
    exact ⟨⟨w₁', rel', s₀, _, b, path_snoc e (answers_of_walk kit' tab ((w', (low m).1), (low m).2) x' y' w₁' (low m₁)
      (walk_of low M.sound (still_answer kit' x' p w') t'))⟩, fun ⟨_, _, e⟩ => kd (by subst e; rfl)⟩
  let QK : Keep six := fun _ t _ ν _ => ν = nonceAt 0 ∧ t matches .keygen _
  let y (ρ) := hashOf h "cohort" [rosterOf pk ρ]
  have ne : y 0 ≠ y 1 := by simp only [y, h, hash_roster]; decide
  obtain ⟨m₁, t₁, c₁, k₁⟩ := rosters (L := L.toLow) (w := { pk := pk }) (s := m₀) (.inl rfl) ky (by simp) rfl
  obtain ⟨m₂, t₂, c₂, k₂⟩ := rosters (L := L.toLow) (w := { pk := pk, committees := [(0, rosterOf pk 0, y 0)] }) (s := m₁) (.inr rfl) ky
    (fun x m => by rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_ne_one, fun e => ne (congrArg (hashOf h "cohort" [·]) e)⟩) rfl
  let w₂ : Wires Tri := { pk := pk, committees := [(1, rosterOf pk 1, y 1), (0, rosterOf pk 0, y 0)] }
  have g₂ : Got QK w₂ m₂ := (sd (.committee _ _ _) trivial (sd (.committee _ _ _) trivial
    ⟨{ pk := pk }, ⟨rfl, .nil, rfl, rfl, rfl, rfl⟩, _, [], f₀, .nil _⟩ t₁).1 t₂).1
  have both (w : Wires Tri) (a : w.pk = pk) (b : w.committees = w₂.committees) : Walk.Both h w := by subst a; exact ⟨ky, b, ne⟩
  have on0 (j : Sit) (u : j ∈ Tri.members 0) : [st 0, st 1, st 2][j.val]? = some j := by revert j; decide
  obtain ⟨ls, m₃, ⟨g₃, -⟩, c₃, k₃, n₃, fr⟩ := start_all (L := L) (t := tK) (parts := keyTask (y 0)) (X := fun _ w m => Got QK w m ∧ phase (L.core m) = 0) (s := GameState.init.2)
    ⟨subset_rfl, by decide, by decide, trivial⟩ (fun _ _ _ _ _ _ _ _ a t =>
      (sd (.start _ _ _ fun p e => by
        rw [read_key (hashOf_length ..) e]
        exact ⟨by simp [keyTask], fun t ν _ u v => by cases t <;> simp [keyTask, kindByte] at u; exact ⟨a.2 ▸ v rfl, rfl⟩⟩) trivial a.1 t).imp_right fun u => (u ⟨_, _, rfl⟩).trans a.2)
    (fun _ => rfl) rfl [st 0, st 1, st 2] [] w₂ m₂ GameState.init.1 ⟨g₂, by rw [c₂, c₁, c₀]; rfl⟩
    (c₂.trans (c₁.trans c₀)) (fun _ => ⟨both _ rfl rfl, .inl ⟨rfl, rfl⟩⟩) (by rw [(cost key).1]; have := k₁.1; have := k₂.1; omega) (by decide)
    (by rw [act_key]; decide) (fun j u l => by rw [lead rfl l] at u; revert u; decide) (fun _ _ _ a m => nomatch m)
  rw [(cost key).1] at k₃
  have : Nonempty (Link Tri) := (fr 0 _ rfl).elim fun l _ => ⟨l⟩
  choose! lk hl fl using fun j (u : j ∈ act tK) => fr j j (on0 j (act_key ▸ u))
  let ν (j : Sit) : Bytes := if j ∈ act tK then (lk j).nonce else zeros 64
  have seats : ∀ x ∈ ls, x.party ∈ act tK ∧ x = lk x.party := fun x m => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have i3 : i < 3 := (List.getElem?_eq_some_iff.1 hi).1.trans_eq n₃
    let j : Sit := ⟨i, i3.trans (by decide)⟩
    have u : j ∈ act tK := by rw [act_key]; exact mem_filter.2 ⟨mem_univ _, Nat.div_eq_of_lt i3⟩
    have e := Option.some.inj (hi.symm.trans (hl j u))
    have e' : x.party = j := e ▸ (fl j u).1
    rw [e']; exact ⟨u, e⟩
  let r (n) := heard tK (at' tK n) (B n) ν (ridOf tK ν h (keyTask (y 0))) (if n = 0 then some Fin.val else none)
  have rid1 : ridOf tK ν h (keyTask (y 0)) = List.ofFn rid := hash_key _
  have ok := ok₁ r (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (by
    funext i; simp only [r, heard, rid1]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  set S₁ : Sc := ⟨g, tK, T, B, wd, key, κ, _, fun _ => 4, A, q, p, r, [], 3, 4, _, v⟩
  have F : Fit' (S := S₁) ν (keyTask (y 0)) Fin.val Fin.val L := ⟨ok, .inl rfl, fun i => by
      simp only [ν]; split_ifs with u; exacts [(fl i u).2.2.2.2.2.2.2.2.2.2.1, List.length_replicate],
    Fin.val_injective.injOn, fun j u n _ => hears_key j u n, fun _ => rfl,
    fun l r p m e y z a b n c d e' mk s => M.make l r p m e y z a b n c d (e'.trans rid1) mk s, M.next⟩
  let name := dgOf tK ν B h (keyTask (y 0)) 27
  obtain ⟨w₄, m₄, ⟨-, b₄, A₄, -, q₄⟩, g₄, e₄, s₄, l₄, rm₄, rc₄, rc₄'⟩ := run_all' (ct := fun j i => ((lk j).sent i).1) F (N := 27)
    (X := fun n D w m => Got QK w m ∧ w.pk = pk ∧ w.committees = w₂.committees ∧ w.links.length = 3 ∧ 24 ≤ L.room m ∧
      (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧ ∀ j ∈ act tK, 27 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j)
    (fun n D j w m y w' m' l' hj u hD ⟨a1, a2, a3, a4, a5, a6, a7⟩ _ ⟨l₀, h₀, wt₀⟩ mv kp b2 b3 b4 b5 _ _ => ⟨(sd (.reply _ _ _ _ fun l _ e _ v => by
        cases h₀.symm.trans e; rw [wt₀.2.1] at v; exact (v rfl).elim) trivial a1 mv).1, b2.trans a2, b3.trans a3, by simp [b4, a4],
      by have := kp.1; omega, fun x m => by
        rw [b5] at m; rcases List.mem_append.1 m with m | m
        · split_ifs at m with c
          · rw [List.mem_singleton.1 m]; exact ⟨congrArg (dgOf tK ν B h _) c, rfl⟩
          · cases m
        · exact a6 x m, fun i hi c => by
        by_cases e : i = j
        · subst e; rw [lvl_self] at c; rw [b5, if_pos (show n + 1 = passAt S₁.t + S₁.sto from le_antisymm u c)]; exact ⟨_, List.mem_cons_self, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e; have : 27 ≤ n := u.resolve_left (not_not.2 hi); unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨_, m₃, mid_start ok (a := Fin.val) c₃ (fun j u => on0 j (act_key ▸ u)) (fun j u => ⟨lk j, hl j u, fl j u, (if_pos u).symm⟩)
      ⟨fun i u => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := ls) (p := fun x => decide (x.party = i ∧ ν i = x.nonce))).2
          ⟨_, List.mem_of_getElem? (hl i u), decide_eq_true ⟨(fl i u).1, if_pos u⟩⟩)
        have a := List.find?_some hx
        obtain rfl : x = lk i := (of_decide_eq_true a).1 ▸ (seats x (List.mem_of_find?_eq_some hx)).2
        exact ⟨_, hx, (fl i u).2.2.2.2.1.trans (zero_add _), (fl i u).2.2.2.2.2.2.2.2.2.2.2.2⟩,
        fun x m => (seats x m).1⟩ rfl rfl rfl nofun nofun,
      g₃, rfl, rfl, n₃, by have := k₁.1; have := k₂.1; have := k₃.1; omega, nofun, fun j _ c => by simp [lvl] at c⟩
  have lv₄ (j) : S₁.lv 27 ∅ j = 27 := rfl
  have done₄ (j) (u : j ∈ act tK) : (L.core m₄).1.committed.length = 1 ∧ (∀ x ∈ (L.core m₄).1.committed, x.1.1 = tK) ∧ (j, key, v j) ∈ (L.core m₄).2.stored := by
    have := (q₄ j u).1
    rw [lv₄] at this
    revert this; rcases A₄ j with c | c <;> intro this
    · exact absurd this.1 (show ¬ 27 < 23 by decide)
    · rw [this.2.1]; exact ⟨rfl, fun x m => by rw [List.mem_singleton.1 m]; rfl, this.2.2.1 le_rfl⟩
  have u0 : st 0 ∈ act tK := by rw [act_key]; decide
  have all (j : Sit) : j ∈ act (tH key) := act_hand key ▸ mem_univ j
  let parts := handTask (y 0) name (y 1) (Approvals.keyOf g h key.rho key.t)
  let z := (L.core m₄).1
  let s := (L.core m₄).2
  have tasks : ∀ a ∈ z.runs, a.transcript.task = tK := fun a m => (b₄.tasks a m).elim id id
  have z3 : z.runs.length = 3 := b₄.len
  have fin (j : Sit) : (List.finRange 6)[j.val]? = some j := by
    rw [List.getElem?_eq_getElem (by simp; exact j.2), List.getElem_finRange]; rfl
  let Q₁ : Keep six := fun _ t _ ν _ => t matches .reshare .. → ν = nonceAt 1
  have old₄ : ∀ l ∈ w₄.links, l.nonce = nonceAt 0 ∧ l.task matches .keygen _ := let ⟨_, r, _⟩ := g₄; r.keeps
  have g₄' : Got Q₁ w₄ m₄ := let ⟨w', r, a⟩ := g₄; ⟨w', r.change fun l m v => by
    have := (old₄ l m).2; revert this v; cases l.task <;> simp, a⟩
  obtain ⟨ls', m₅, ⟨g₅, -⟩, c₅, -, n₅, fr'⟩ := start_all (L := L) (t := tH key) (parts := parts) (X := fun _ w m => Got Q₁ w m ∧ phase (L.core m) = 1) (s := s)
    ⟨by show Tri.members 0 ⊆ Tri.members key.committee; rw [home], ⟨st 0, show _ ∈ Tri.members 0 by decide⟩, show 3 ≤ #(Tri.members 0) by decide, by rw [home]; decide, rfl,
      ⟨st 3, by decide⟩⟩ (fun _ _ _ _ _ _ _ _ a t =>
      (sd (.start _ _ _ fun p e => by
        rw [read_hand (hashOf_length ..) List.length_ofFn (hashOf_length ..) (hashOf_length ..) e]
        exact ⟨by simp [handTask], fun t ν _ u v k => by cases t <;> simp at k; exact a.2 ▸ v rfl⟩) trivial a.1 t).imp_right fun u => (u ⟨_, _, rfl⟩).trans a.2) (fun j => by
      simp only [State.share]; split_ifs with u
      · rw [Option.isSome_map]; exact List.find?_isSome.2 ⟨_, (done₄ j (act_key ▸ (u : j ∈ Tri.members 0))).2.2, by simp⟩
      · rfl) rfl (List.finRange 6) [] w₄ m₄ z ⟨g₄', if_neg (List.ne_nil_of_mem (done₄ _ u0).2.2)⟩ rfl
    (fun j => ⟨both _ e₄ s₄, .inr ⟨name, key, List.length_ofFn, home, rc₄, by
      by_cases u : j ∈ Tri.members 0
      exacts [(rc₄' j (act_key ▸ u) le_rfl).imp fun _ v => ⟨v.1, fun _ => v.2⟩, (rc₄' _ u0 le_rfl).imp fun _ v => ⟨v.1, (u · |>.elim)⟩], by rw [e₄], rfl⟩⟩)
    (by rw [(cost key).2]; exact rm₄) (by rw [z3]; decide) (fun j _ => all j) (fun j u l => by rw [lead rfl l] at u; revert u; decide)
    (fun _ _ _ a m => by rw [tasks a m]; simp [Task.cap])
  choose lk' hl' fl' using fun j : Sit => fr' j j (fin j)
  let ν' (j : Sit) : Bytes := (lk' j).nonce
  let w₅ : Wires Tri := { w₄ with links := w₄.links ++ ls' }
  have at₅ (j : Sit) : w₅.links[3 + j.val]? = some (lk' j) := by
    rw [List.getElem?_append_right (by omega), l₄, Nat.add_sub_cancel_left]; exact hl' j
  have new₅ (j : Sit) : ν' j = nonceAt 1 := let ⟨_, r, _⟩ := g₅; r.keeps _ (List.mem_of_getElem? (at₅ j)) (by rw [(fl' j).2.1])
  let Q₂ : Keep six := fun j _ p ν s => ν = nonceAt 0 ∨ p = parts ∧ s = (lk' j).sent
  have g₅' : Got Q₂ w₅ m₅ := let ⟨w', r, a⟩ := g₅; ⟨w', r.change fun l m => (List.mem_append.1 m).imp (fun m => (old₄ l m).1) fun m => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have i6 : i < 6 := (List.getElem?_eq_some_iff.1 hi).1.trans_eq (n₅.trans List.length_finRange)
    have e := Option.some.inj (hi.symm.trans (hl' ⟨i, i6⟩))
    have e' : l.party = ⟨i, i6⟩ := e ▸ (fl' _).1
    rw [e']; exact ⟨e ▸ (fl' _).2.2.1, congrArg Link.sent e⟩, a⟩
  choose mt hm using fun i : Sit => Option.isSome_iff_exists.1 ((List.find?_isSome (xs := w₅.links) (p := fun x => decide (x.party = i ∧ ν' i = x.nonce))).2
    ⟨_, List.mem_of_getElem? (at₅ i), decide_eq_true ⟨(fl' i).1, rfl⟩⟩)
  let r' (n) := heard (tH key) (at' (tH key) n) (handB key v n) ν' (ridOf (tH key) ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  have rid2 : ridOf (tH key) ν' h parts = List.ofFn rid₂ := hash_hand _
  let S₂ := handSc g key v r' z.committed
  have ok₂ : S₂.Ok := hand_ok g v (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (done₄ _ u0).1
    (List.lookup_eq_none_iff.2 fun x m => by simpa using fun e : S₂.I = x.1 => nomatch (e ▸ (done₄ _ u0).2.1 x m : S₂.I.1 = tK))
  have F₂ : Fit' (S := S₂) ν' parts (fun i => (mt i).first) (fun j => 3 + j.val) L := ⟨ok₂, .inr ⟨key, home, rfl⟩, fun i => (fl' i).2.2.2.2.2.2.2.2.2.2.1,
    fun i _ j _ e => Fin.ext (by simpa using e), fun j _ n u => hears_hand key j n u, fun _ => rfl,
    fun l r p m e y z a b _ _ d e' mk s => M.hand l key r p m e y z a b d (e'.trans rid2) mk (by
      rw [show (if l.n = passAt S₂.t then S₂.wd l.party else 0) = 0 by split_ifs <;> rfl] at s; exact s), M.next⟩
  let key' : KeyInfo := { key with runNo := 1, committee := 1 }
  let name' := dgOf (tH key) ν' (handB key v) h parts 6
  obtain ⟨w₆, m₆, ⟨-, -, A₆, -, q₆⟩, g₆, o₆, k₆, n₆⟩ := run_all' (ct := fun j i => ((lk' j).sent i).1) F₂ (N := 6)
    (X := fun n D w m => Got Q₂ w m ∧ (∀ c < 3, w.links[c]? = w₄.links[c]?) ∧ w₄.stored ⊆ w.stored ∧
      ∀ j ∉ Tri.members 0, 6 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j ∧ x.2.1 = name' ∧ x.2.2.1 = key')
    (fun n D j w m y w' m' l' hj u hD ⟨a1, a2, a3, a7⟩ mts ⟨l₀, h₀, wt₀⟩ mv kp b2 b3 b4 b5 _ _ => ⟨(sd (.reply _ _ _ _ fun l x e n0 _ cx z mz => by
        cases h₀.symm.trans e
        obtain rfl : n = 0 := wt₀.2.2.2.1.symm.trans n0
        obtain ⟨_, r, _⟩ := a1
        exact as_sent (t := tH key) (S := S₂) (lk := lk') (.inr ⟨key, home, rfl⟩) wt₀ F₂.nonce (mts rfl) (fun b m v => (r.keeps b m).resolve_left fun q => by
          rw [v, new₅] at q; exact absurd q (by decide)) cx z mz) trivial a1 mv).1,
      fun c v => by rw [b4, List.getElem?_set_ne (by omega)]; exact a2 c v, fun _ m => b5 ▸ List.mem_append_right _ (a3 m), fun i hi c => by
        by_cases e : i = j
        · subst e
          have u : n < 3 + if i ∈ Tri.members 0 then 2 else 3 := u
          rw [lvl_self] at c; rw [if_neg hi] at u
          obtain rfl : n = 5 := by omega
          rw [b5, if_pos (show 5 + 1 = passAt S₂.t + S₂.sto from rfl)]; exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨a1, a2, a3, a7⟩ => ⟨a1, a2, a3, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e
        have : 3 + (if i ∈ Tri.members 0 then 2 else 3) ≤ n := u.resolve_left (not_not.2 (all i))
        rw [if_neg hi] at this; unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨a1, a2, a3, a7⟩ => ⟨a1, a2, a3, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨w₅, m₅, mid_start ok₂ (a := Fin.val) c₅ (fun j _ => fin j) (fun j _ => ⟨lk' j, at₅ j, fl' j, rfl⟩)
      ⟨fun i _ => ⟨_, hm i, rfl, (fl' i).2.2.2.2.2.2.2.2.2.2.2.2⟩, fun x _ => all _⟩ b₄.tables rfl (by rw [z3]; rfl) tasks
      ⟨fun y m _ => ⟨(b₄.recs y m).1, (b₄.recs y m).2.1⟩, fun j u => (done₄ j (act_key ▸ u)).2.2⟩,
      g₅', fun c v => List.getElem?_append_left (by omega), fun _ => id, fun j _ c => by simp [lvl] at c⟩
  obtain ⟨w', rel, got⟩ := g₆
  have up (x) (m : x ∈ w₆.stored) : (x.1, x.2.1, x.2.2.1.up, x.2.2.2) ∈ w'.stored := rel.stored ▸ List.mem_map.2 ⟨x, m, rfl⟩
  have home' : key.up.committee = 0 := home
  refine ⟨six, kit', tab, pk, _, key.up, 1, 1, kit_ok, six_sized, M.fair, got, rel.fallen, by rw [home']; decide, by rw [home']; exact ⟨st 0, show st 0 ∈ Tri.members 0 by decide⟩,
    ⟨st 3, show st 3 ∈ Tri.members 1 by decide⟩, fun (j : Sit) u => ?_, fun (j : Sit) (u : j ∈ Tri.members 1) => ?_⟩
  · have u : j ∈ act tK := by rw [home'] at u; exact act_key ▸ u
    obtain ⟨x, m, e⟩ := rc₄' j u le_rfl
    exact ⟨_, up x (k₆ m), e, congrArg KeyInfo.up (rc₄ x m).2⟩
  · have u' : j ∉ Tri.members 0 := by revert u; revert j; decide
    obtain ⟨x, m, e, e₁, e₂⟩ := n₆ j u' le_rfl
    obtain ⟨ru, l, hl, wt, -⟩ := q₆ j (all j)
    have lv : S₂.lv 6 ∅ j = 6 := by show min 6 (3 + if j ∈ Tri.members 0 then 2 else 3) = 6; rw [if_neg u']; rfl
    rw [lv] at wt ru
    have has : (j, key', S₂.v j) ∈ (L.core m₆).2.stored := by
      revert ru; rcases A₆ j with c | c <;> intro ru
      · exact absurd ru.1 (show ¬ 6 < 3 by decide)
      · exact ru.2.2.1 le_rfl
    refine ⟨?_, ?_⟩
    swap
    · obtain ⟨ag, dr, -⟩ := (MoulinMajority.Adaptive.OnBytes.Witness.onEachPath six kit' tab).1 pk _ got
      have pl : kit'.places j = {j} := by ext i; exact MoulinMajority.Adaptive.OnBytes.Witness.mem_places.trans mem_singleton.symm
      obtain ⟨y, s', e, -, who, what, -⟩ := MoulinMajority.Adaptive.OnBytes.Witness.served six kit' tab _ j ag dr rfl (by erw [rel.fallen]; exact notMem_empty _) fun ρ => by
        erw [rel.fallen, pl, empty_union]; exact (card_le_card inter_subset_right).trans ((card_singleton j).le.trans (by simp [MoulinMajority.Adaptive.Setup.f]))
      obtain ⟨x, mx, ex⟩ := List.mem_map.1 ((who j).2 rfl)
      refine ⟨y, s', by erw [MoulinMajority.Adaptive.OnBytes.Witness.Answers, e]; exact (PMF.mem_support_pure_iff _ _).2 rfl, x, mx, ex, S₂.v j, ((what x mx).1 _ _).2 ?_⟩
      rw [ex]; show _ ∈ (low m₆).1.2.s.stored
      erw [(M.core m₆).2.2.2]; exact List.mem_map.2 ⟨_, has, rfl⟩
    obtain ⟨l', hl', a⟩ := forall₂_get rel.links _ l hl
    refine ⟨_, up x m, l', List.mem_of_getElem? hl', e, congrArg KeyInfo.up e₂, by rw [a.1]; exact wt.1, ?_,
      by rw [a.1]; exact e₁.trans (wt.2.2.2.2.2.2.2 (by decide)).2.1.symm⟩
    rw [a.1, home']; exact congrArg (upT (G := six)) wt.2.1
end MoulinMajority.ByteMove.Hand.Carried
