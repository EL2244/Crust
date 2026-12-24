import MoulinMajority.Witness.OnBytes.RunIdealWave
import MoulinMajority.Witness.ResharingOnBytes.Lay
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Hand.Walk
open MoulinMajority.ByteMove.Run.Ideal (σ₀)

theorem title_of (a b : Bytes) : titleOf (a ++ (b ++ zeros 64)) = zeros 64 := by
  rw [titleOf, ← List.append_assoc]; exact List.drop_left' (by simp [zeros]; omega)
theorem label_of (a : Bytes) (x : Fin 256) : labelOf (a ++ (.replicate 32 x ++ zeros 64)) = .replicate 32 x := by
  rw [labelOf, List.drop_left' (by simp [zeros]), List.take_left' (by simp)]
theorem title {pk} (_ : Keys pk) : titleOf (rosterOf pk 0) = titleOf (rosterOf pk 1) := (title_of ..).trans (title_of ..).symm
theorem labels {pk} (_ : Keys pk) : labelOf (rosterOf pk 0) ≠ labelOf (rosterOf pk 1) := by rw [rosterOf, rosterOf, label_of, label_of]; decide
theorem long {l : Link Tri} {b y j a x y' z} (rd : Reads l b y) (s : l.party = j) (e : l.fields = [.echo "stored" a a]) (u : a = [x, y', z]) (m : j ∈ a) :
    1 < y.length := by
  have := rd.1 _ _ _ _ _ e (s ▸ m)
  rw [List.length_erase_of_mem (s ▸ m), u] at this
  exact lt_of_lt_of_le (show 1 < 64 by decide) this
theorem verifies (g : Oracles) (pk : PK) (m) : Verifies (Run.Ideal.flat g) pk m σ₀ := by
  have h0 (y) : Run.Ideal.flat g (.h y) = (0 : Out) := rfl
  unfold Verifies; simp only [h0]; simp only [σ₀, and_true]; simp [size, centred]
theorem joins {a b : Bytes} (ne : a ≠ b) (j : Sit) : (Tri.committee j, b) ∈ [(1, b), (0, a)] ↔ j ∈ Tri.members 1 := by simp [Setup.members, ne.symm]
set_option maxHeartbeats 1000000 in
theorem approved_of (machine2 : Machine2) : Wit.ResharesApproved := by
  obtain ⟨g', T, B, rid, wd, key, v, K⟩ := keyValues
  replace K : KeyRun (Run.Ideal.flat g') T B rid wd key v := by unfold KeyRun Late' at K ⊢; rw [Run.Ideal.served_flat]; exact K
  set g := Run.Ideal.flat g'
  obtain ⟨ρ₀, T₀⟩ := key_is K
  obtain ⟨κ, A, q, p, ok₁⟩ := key_ok K
  obtain ⟨-, -, -, ⟨pl, -⟩, wide, home, -⟩ := K
  let rid₂ : Dig := Run.Ideal.mark rid 100
  let h := table2 rid
  obtain ⟨tab, L, M⟩ := machine2.2 g T rid rid₂ wd h pl wide (by simp [List.ofFn_succ, rid₂, Run.Ideal.mark])
  obtain ⟨pk, m₀, f₀, ky, c₀, r₀⟩ := M.first
  have sd := M.sound
  let y (ρ) := hashOf h "cohort" [rosterOf pk ρ]
  have ne : y 0 ≠ y 1 := fun e => by
    have := Run.Ideal.mark_inj (List.ofFn_injective e); rw [code_roster, code_roster] at this; exact absurd this (by decide)
  let r₀ : Report := ⟨y 0, dgm rid 27, key.rho, key.t, []⟩
  let r₁ : Report := ⟨y 1, dgm rid 106, key.rho, key.t, r₀.name⟩
  let f₃ (i : ℕ) : Bytes := if i = 204 then encode [label "cohort", rosterOf pk 0] else if i = 205 then encode [label "cohort", rosterOf pk 1]
    else if i = 201 then imageIn g r₀ else if i = 202 then keyIn g h r₀ else holdsIn r₀
  have k0 : Tag rid 200 210 f₃ (encode [label "cohort", rosterOf pk 0]) := ⟨204, by omega, by omega, rfl, code_roster ..⟩
  have k1 : Tag rid 200 210 f₃ (encode [label "cohort", rosterOf pk 1]) := ⟨205, by omega, by omega, rfl, code_roster ..⟩
  have k2 : Tag rid 200 210 f₃ (keyIn g h r₀) := ⟨202, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_key _)⟩
  have k3 : Tag rid 200 210 f₃ (imageIn g r₀) := ⟨201, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_image _)⟩
  have k4 : Tag rid 200 210 f₃ (holdsIn r₀) := ⟨203, by omega, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_holds _)⟩
  obtain ⟨m₁, t₁, c₁, k₁⟩ := rosters (L := L.toLow) (w := { pk := pk }) (s := m₀) (.inl rfl) ky (by simp) rfl
  obtain ⟨m₂, t₂, c₂, k₂⟩ := rosters (L := L.toLow) (w := { pk := pk, committees := [(0, rosterOf pk 0, y 0)] }) (s := m₁) (.inr rfl) ky
    (fun x m => by rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_ne_one, fun e => ne (congrArg (hashOf h "cohort" [·]) e)⟩) rfl
  let w₂ : Wires Tri := { pk := pk, committees := [(1, rosterOf pk 1, y 1), (0, rosterOf pk 0, y 0)] }
  let ρs := [(1, y 1), (0, y 0)]
  obtain ⟨d₁, g₁, y₁, tr₁⟩ := gate_roster sd (K := Tag rid 200 210 f₃) (d := { pk := pk }) (z := ({ pk := pk }, m₀)) (.first f₀) k0 ⟨nofun, rfl, rfl, rfl⟩ t₁
  obtain ⟨d₂, g₂, y₂, tr₂⟩ := gate_roster sd g₁ k1 y₁ t₂
  let τ₁ (j : Sit) : Trace Tri := ⟨j, keyTask (y 0), ⟨[], [], 0, 0, []⟩, y 0, true, true, 0, [], true⟩
  have both (w : Wires Tri) (a : w.pk = pk) (b : w.committees = w₂.committees) : Walk.Both h w := by subst a; exact ⟨ky, b, ne⟩
  have on0 (j : Sit) (u : j ∈ Tri.members 0) : [st 0, st 1, st 2][j.val]? = some j := by revert j; decide
  obtain ⟨ls, m₃, ⟨d₃, g₃, y₃, tr₃⟩, c₃, k₃, n₃, fr⟩ := start_all (L := L) (t := tK) (parts := keyTask (y 0)) (s := GameState.init.2)
    (X := fun D w m => ∃ d, Rch tab d (w, m) ∧ Kept' (Tag rid 200 210 f₃) ρs [] d ∧ d.traces = D.map τ₁)
    ⟨subset_rfl, by decide, by decide, trivial⟩ (fun D j _ _ _ _ _ u ⟨d, a, b, c⟩ t => by
      obtain ⟨d', a', b', c'⟩ := gate_key sd rfl k0 a b (by rw [(mem_filter.1 (show j ∈ Tri.members 0 from act_key ▸ u)).2]; simp [ρs, y]) t
      exact ⟨d', a', b', by rw [c', c, List.map_append]; rfl⟩)
    (fun _ => rfl) rfl [st 0, st 1, st 2] [] w₂ m₂ GameState.init.1 ⟨d₂, g₂, y₂, tr₂.trans tr₁⟩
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
  have rid1 : ridOf tK ν h (keyTask (y 0)) = List.ofFn rid :=
    congrArg List.ofFn ((congrArg (Run.Ideal.mark rid) ((code2_of (by decide) (by decide)).trans (Run.Ideal.code_key_rid _))).trans Run.Ideal.mark_zero)
  have ok := ok₁ r (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (by
    funext i; simp only [r, heard, rid1]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  set S₁ : Sc := ⟨g, tK, T, B, wd, key, κ, _, fun _ => 4, A, q, p, r, [], 3, 4, _, v⟩
  have F : Fit (S := S₁) ν (keyTask (y 0)) Fin.val Fin.val L := ⟨ok, .inl rfl, fun i => by
      simp only [ν]; split_ifs with u; exacts [(fl i u).2.2.2.2.2.2.2.2.2.2.1, List.length_replicate],
    Fin.val_injective.injOn, fun j u n _ => hears_key j u n, fun _ => rfl,
    fun l r p m e y z a b c d e' mk s => M.make l r p m e y z a b c d (e'.trans rid1) mk s, M.next⟩
  let name := dgOf tK ν B h (keyTask (y 0)) 27
  have rd1 : ridOf tK ν h (keyTask (y 0)) = dgm rid 0 := rid1.trans (congrArg List.ofFn Run.Ideal.mark_zero.symm)
  have nm : name = r₀.name := dg_dgm rd1 27
  let E₁ : Seen := ⟨0, keyTask (y 0), true, fun _ => true, r₀, r₀, 26⟩
  let f₁ := chain rid 0 (encode (label "rid" :: (keyTask (y 0) ++ (tK.partyList ++ tK.receiverList).map ν))) fun n => commonOf tK (at' tK n) (B n) ν
  let K₁ (x : Bytes) : Prop := Tag rid 200 210 f₃ x ∨ Tag rid 0 100 f₁ x
  obtain ⟨w₄, m₄, ⟨-, b₄, A₄, -, q₄⟩, ⟨d₄, g₄, y₄⟩, e₄, s₄, l₄, rm₄, rc₄, rc₄'⟩ := run_all (ct := fun j i => ((lk j).sent i).1) F (N := 27)
    (X := fun n D w m => (∃ d, Rch tab d (w, m) ∧ Lay rid E₁ S₁ Fin.val K₁ d₃ n D d) ∧ w.pk = pk ∧ w.committees = w₂.committees ∧ w.links.length = 3 ∧ 24 ≤ L.room m ∧
      (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧ ∀ j ∈ act tK, 27 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j)
    (fun n D j w m y w' m' l' hj u hD ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ mv kp b2 b3 b4 b5 wt rd => ⟨Lay.step sd (.inl rfl) F.nonce F.apart rd1 rfl
      (by rw [y₃.disk]; nofun) rfl ((if_pos rfl).mpr ⟨rfl, rfl, ρ₀, T₀⟩) ⟨.inr ⟨0, le_rfl, by omega, rfl, (code2_of (by decide) (by decide)).trans (Run.Ideal.code_key_rid _)⟩, .inl k2, .inl k3,
        .inr (tag_view (by omega) (by have : n < 27 := u; omega))⟩ hj u hD a0 a1 mv fun _ e => long rd wt.1 (a := tK.partyList) (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, show n = 26 from e]; rfl) sort0 ((mem_sort _).2 (show j ∈ Tri.members 0 from act_key ▸ hj)), b2.trans a2, b3.trans a3, by simp [b4, a4],
      by have := kp.1; omega, fun x m => by
        rw [b5] at m; rcases List.mem_append.1 m with m | m
        · split_ifs at m with c
          · rw [List.mem_singleton.1 m]; exact ⟨congrArg (dgOf tK ν B h _) c, rfl⟩
          · cases m
        · exact a6 x m, fun i hi c => by
        by_cases e : i = j
        · subst e; rw [lvl_self] at c; rw [b5, if_pos (show n + 1 = passAt S₁.t + S₁.sto from le_antisymm u c)]; exact ⟨_, List.mem_cons_self, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ => ⟨⟨d, a0, a1.skip u⟩, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e; have : 27 ≤ n := u.resolve_left (not_not.2 hi); unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨⟨d, a0, a1⟩, a2, a3, a4, a5, a6, a7⟩ => ⟨⟨d, a0, a1.congr fun j _ => lv_next n j⟩, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨_, m₃, mid_start ok (a := Fin.val) c₃ (fun j u => on0 j (act_key ▸ u)) (fun j u => ⟨lk j, hl j u, fl j u, (if_pos u).symm⟩)
      ⟨fun i u => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := ls) (p := fun x => decide (x.party = i ∧ ν i = x.nonce))).2
          ⟨_, List.mem_of_getElem? (hl i u), decide_eq_true ⟨(fl i u).1, if_pos u⟩⟩)
        have a := List.find?_some hx
        obtain rfl : x = lk i := (of_decide_eq_true a).1 ▸ (seats x (List.mem_of_find?_eq_some hx)).2
        exact ⟨_, hx, (fl i u).2.2.2.2.1.trans (zero_add _), (fl i u).2.2.2.2.2.2.2.2.2.2.2.2⟩,
        fun x m => (seats x m).1⟩ rfl rfl rfl nofun nofun,
      ⟨d₃, g₃, fun x m => .inl (y₃.seen x m), fun j u => ⟨τ₁ j, by rw [tr₃, List.nil_append, List.getElem?_map, on0 j (act_key ▸ u)]; rfl,
        rfl, rfl, rfl, rfl, nofun, rfl, rfl, rfl, (if_pos rfl).mpr ⟨rfl, nofun⟩⟩, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun _ => .inl, fun j _ _ c => by
          simp [Sc.lv, lvl] at c⟩, rfl, rfl, n₃, by have := k₁.1; have := k₂.1; have := k₃.1; omega, nofun, fun j _ c => by simp [lvl] at c⟩
  have lv₄ (j) : S₁.lv 27 ∅ j = 27 := rfl
  have done₄ (j) (u : j ∈ act tK) : (L.core m₄).1.committed.length = 1 ∧ (∀ x ∈ (L.core m₄).1.committed, x.1.1 = tK) ∧ (j, key, v j) ∈ (L.core m₄).2.stored := by
    have := (q₄ j u).1
    rw [lv₄] at this
    revert this; rcases A₄ j with c | c <;> intro this
    · exact absurd this.1 (show ¬ 27 < 23 by decide)
    · rw [this.2.1]; exact ⟨rfl, fun x m => by rw [List.mem_singleton.1 m]; rfl, this.2.2.1 le_rfl⟩
  have u0 : st 0 ∈ act tK := by rw [act_key]; decide
  have all (j : Sit) : j ∈ act (tH key) := act_hand key ▸ mem_univ j
  let parts := handTask (y 0) r₀.name (y 1) (Approvals.keyOf g h key.rho key.t)
  let jn (j : Sit) : Bool := decide (j ∈ Tri.members 1)
  let τ₂ (j : Sit) : Trace Tri := ⟨j, parts, r₀, y 1, false, jn j, 0, [], true⟩
  have disk₄ : ∀ e ∈ d₄.disk, e.2 = r₀ := fun e m => (y₄.disk e m).elim (by rw [y₃.disk]; nofun) (·.1)
  have has₄ (j) (u : j ∈ Tri.members 0) : (j, r₀) ∈ d₄.disk := y₄.full j (act_key ▸ u) rfl (by rw [lv₄]; exact Nat.lt_succ_self 26)
  have ce : Takes' g h (r₀, σ₀) := ⟨⟨hashOf_length .., List.length_ofFn, .inl rfl⟩, verifies g' _ _⟩
  have other (j : Sit) (u : ¬ jn j) : j ∈ Tri.members 0 := by revert u; simp only [jn]; revert j; decide
  let z := (L.core m₄).1
  let s := (L.core m₄).2
  have tasks : ∀ a ∈ z.runs, a.transcript.task = tK := fun a m => (b₄.tasks a m).elim id id
  have z3 : z.runs.length = 3 := b₄.len
  have fin (j : Sit) : (List.finRange 6)[j.val]? = some j := by
    rw [List.getElem?_eq_getElem (by simp; exact j.2), List.getElem_finRange]; rfl
  obtain ⟨ls', m₅, ⟨d₅, g₅, y₅, tr₅, sp₅⟩, c₅, -, n₅, fr'⟩ := start_all (L := L) (t := tH key) (parts := parts) (s := s)
    (X := fun D w m => ∃ d, Rch tab d (w, m) ∧ Kept' K₁ ρs d₄.disk d ∧ d.traces = d₄.traces ++ D.map τ₂ ∧ ∀ j ∈ D, ∃ p, (j, ⟨j, jn j, r₀, y 1, p⟩) ∈ d.spent)
    ⟨by show Tri.members 0 ⊆ Tri.members key.committee; rw [home], ⟨st 0, show _ ∈ Tri.members 0 by decide⟩, show 3 ≤ #(Tri.members 0) by decide, by rw [home]; decide, rfl,
      ⟨st 3, by decide⟩⟩ (fun D j _ _ _ _ _ _ ⟨d, a, b, c, e⟩ t => by
      obtain ⟨d', a', b', c', p, e'⟩ := gate_hand sd (r₀ := r₀) (jn := jn j) rfl rfl ne (title ky) (labels ky) ce ⟨.inl k0, .inl k1, .inl k2, .inl k3, .inl k4⟩ a b disk₄
        (decide_eq_decide.2 (joins ne j)) (fun u => has₄ j (other j u)) t
      refine ⟨d', a', b', by rw [c', c, List.map_append, List.append_assoc]; rfl, fun i m => ?_⟩
      rcases List.mem_append.1 m with m | m
      exacts [(e i m).imp fun _ v => e' ▸ List.mem_cons_of_mem _ v, List.mem_singleton.1 m ▸ ⟨p, e' ▸ List.mem_cons_self⟩]) (fun j => by
      simp only [State.share]; split_ifs with u
      · rw [Option.isSome_map]; exact List.find?_isSome.2 ⟨_, (done₄ j (act_key ▸ (u : j ∈ Tri.members 0))).2.2, by simp⟩
      · rfl) rfl (List.finRange 6) [] w₄ m₄ z
    ⟨d₄, g₄, ⟨y₄.seen, y₄.same.1.trans y₃.rosters, rfl, y₄.same.2.1.trans y₃.grants⟩, by simp, nofun⟩ rfl
    (fun j => ⟨both _ e₄ s₄, .inr ⟨r₀.name, key, List.length_ofFn, home, nm ▸ rc₄, by
      by_cases u : j ∈ Tri.members 0
      exacts [(rc₄' j (act_key ▸ u) le_rfl).imp fun _ v => ⟨v.1, fun _ => v.2⟩, (rc₄' _ u0 le_rfl).imp fun _ v => ⟨v.1, (u · |>.elim)⟩], by rw [e₄], rfl⟩⟩)
    (by rw [(cost key).2]; exact rm₄) (by rw [z3]; decide) (fun j _ => all j) (fun j u l => by rw [lead rfl l] at u; revert u; decide)
    (fun _ _ _ a m => by rw [tasks a m]; simp [Task.cap])
  choose lk' hl' fl' using fun j : Sit => fr' j j (fin j)
  let ν' (j : Sit) : Bytes := (lk' j).nonce
  let w₅ : Wires Tri := { w₄ with links := w₄.links ++ ls' }
  have at₅ (j : Sit) : w₅.links[3 + j.val]? = some (lk' j) := by
    rw [List.getElem?_append_right (by omega), l₄, Nat.add_sub_cancel_left]; exact hl' j
  choose mt hm using fun i : Sit => Option.isSome_iff_exists.1 ((List.find?_isSome (xs := w₅.links) (p := fun x => decide (x.party = i ∧ ν' i = x.nonce))).2
    ⟨_, List.mem_of_getElem? (at₅ i), decide_eq_true ⟨(fl' i).1, rfl⟩⟩)
  let r' (n) := heard (tH key) (at' (tH key) n) (handB key v n) ν' (ridOf (tH key) ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  have rid2 : ridOf (tH key) ν' h parts = List.ofFn rid₂ := congrArg (fun c => List.ofFn (Run.Ideal.mark rid c)) (code_hand _)
  let S₂ := handSc g key v r' z.committed
  have ok₂ : S₂.Ok := hand_ok g v (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (done₄ _ u0).1
    (List.lookup_eq_none_iff.2 fun x m => by simpa using fun e : S₂.I = x.1 => nomatch (e ▸ (done₄ _ u0).2.1 x m : S₂.I.1 = tK))
  have F₂ : Fit (S := S₂) ν' parts (fun i => (mt i).first) (fun j => 3 + j.val) L := ⟨ok₂, .inr ⟨key, home, rfl⟩, fun i => (fl' i).2.2.2.2.2.2.2.2.2.2.1,
    fun i _ j _ e => Fin.ext (by simpa using e), fun j _ n u => hears_hand key j n u, fun _ => rfl,
    fun l r p m e y z a b _ d e' mk s => M.hand l key r p m e y z a b d (e'.trans rid2) mk (by
      rw [show (if l.n = passAt S₂.t then S₂.wd l.party else 0) = 0 by split_ifs <;> rfl] at s; exact s), M.next⟩
  let key' : KeyInfo := { key with runNo := 1, committee := 1 }
  let E₂ : Seen := ⟨100, parts, false, jn, r₀, r₁, 5⟩
  let f₂ := chain rid 100 (encode (label "rid" :: (parts ++ ((tH key).partyList ++ (tH key).receiverList).map ν'))) fun n => commonOf (tH key) (at' (tH key) n) (handB key v n) ν'
  let K₂ (x : Bytes) : Prop := K₁ x ∨ Tag rid 100 200 f₂ x
  have t3 : d₄.traces.length = 3 := by rw [y₄.same.2.2.2.1, tr₃]; rfl
  let name' := dgOf (tH key) ν' (handB key v) h parts 6
  obtain ⟨w₆, m₆, ⟨-, b₆, A₆, -, q₆⟩, ⟨d₆, g₆, y₆⟩, o₆, k₆, n₆⟩ := run_all (ct := fun j i => ((lk' j).sent i).1) F₂ (N := 6)
    (X := fun n D w m => (∃ d, Rch tab d (w, m) ∧ Lay rid E₂ S₂ (fun j => 3 + j.val) K₂ d₅ n D d) ∧ (∀ c < 3, w.links[c]? = w₄.links[c]?) ∧ w₄.stored ⊆ w.stored ∧
      ∀ j ∉ Tri.members 0, 6 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j ∧ x.2.1 = name' ∧ x.2.2.1 = key')
    (fun n D j w m y w' m' l' hj u hD ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ mv kp b2 b3 b4 b5 wt rd => ⟨Lay.step sd (.inr ⟨key, home, rfl⟩) F₂.nonce F₂.apart rid2 rfl
      (fun e m => by rw [disk₄ e (y₅.disk ▸ m)]; exact ne) rfl ((if_neg Bool.false_ne_true).mpr ⟨rfl, rfl, rfl⟩)
      ⟨.inr ⟨100, le_rfl, by omega, rfl, code_hand _⟩, .inl (.inl k2), .inl (.inl k3), .inr (tag_view (by omega) (by
        have : n < 3 + if j ∈ Tri.members 0 then 2 else 3 := u; split_ifs at this <;> omega))⟩ hj u hD a0 a1 mv fun a e => long rd wt.1 (a := (tH key).receiverList) (by
        rw [Link.fields, if_pos wt.2.2.2.2.1, wt.2.2.2.1, wt.2.1, show n = 5 from e]; rfl) sort1 ((mem_sort _).2 (of_decide_eq_true a)),
      fun c v => by rw [b4, List.getElem?_set_ne (by omega)]; exact a2 c v, fun _ m => b5 ▸ List.mem_append_right _ (a3 m), fun i hi c => by
        by_cases e : i = j
        · subst e
          have u : n < 3 + if i ∈ Tri.members 0 then 2 else 3 := u
          rw [lvl_self] at c; rw [if_neg hi] at u
          obtain rfl : n = 5 := by omega
          rw [b5, if_pos (show 5 + 1 = passAt S₂.t + S₂.sto from rfl)]; exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ => ⟨⟨d, a0, a1.skip u⟩, a2, a3, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e
        have : 3 + (if i ∈ Tri.members 0 then 2 else 3) ≤ n := u.resolve_left (not_not.2 (all i))
        rw [if_neg hi] at this; unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨⟨d, a0, a1⟩, a2, a3, a7⟩ => ⟨⟨d, a0, a1.congr fun j _ => lv_next n j⟩, a2, a3, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨w₅, m₅, mid_start ok₂ (a := Fin.val) c₅ (fun j _ => fin j) (fun j _ => ⟨lk' j, at₅ j, fl' j, rfl⟩)
      ⟨fun i _ => ⟨_, hm i, rfl, (fl' i).2.2.2.2.2.2.2.2.2.2.2.2⟩, fun x _ => all _⟩ b₄.tables rfl (by rw [z3]; rfl) tasks
      ⟨fun y m _ => ⟨(b₄.recs y m).1, (b₄.recs y m).2.1⟩, fun j u => (done₄ j (act_key ▸ u)).2.2⟩,
      ⟨d₅, g₅, fun x m => .inl (y₅.seen x m), fun j _ => ⟨τ₂ j, by
          rw [tr₅, List.getElem?_append_right (by omega), t3, Nat.add_sub_cancel_left]
          exact List.getElem?_map.trans (congrArg (Option.map τ₂) (fin j)),
        rfl, rfl, rfl, rfl, nofun, rfl, rfl, rfl, (if_neg Bool.false_ne_true).mpr rfl⟩, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, fun _ => .inl, fun j _ _ c => by
          simp [Sc.lv, lvl] at c⟩, fun c v => List.getElem?_append_left (by omega), fun _ => id, fun j _ c => by simp [lvl] at c⟩
  have hh : Wit.hashAt kit tab = h := funext M.hash
  have rs : d₆.committees = ρs := y₆.same.1.trans y₅.rosters
  refine ⟨Tri, kit, tab, d₆, _, 0, 1, key.keyNo, r₀, r₁, machine2.1, M.fair, g₆, hh ▸ clean y₆.seen, by decide, ⟨st 0, by decide⟩, ⟨st 3, by decide⟩, rfl, rfl, rfl,
    fun j u => ?_, fun j u => ?_, fun j _ => ?_⟩
  · have u := (mem_sdiff.1 u).1
    exact ⟨y₆.same.2.2.2.2 (y₅.disk ▸ has₄ j u), by rw [rs, (mem_filter.1 u).2]; simp [ρs, r₀], _, M.core m₆ ▸ b₆.recs.2 j u, rfl, rfl, rfl, rfl⟩
  · have u := (mem_sdiff.1 u).1
    have u' : j ∉ Tri.members 0 := by revert u; revert j; decide
    have lv : S₂.lv 6 ∅ j = 6 := by show min 6 (3 + if j ∈ Tri.members 0 then 2 else 3) = 6; rw [if_neg u']; rfl
    have := (q₆ j (all j)).1
    rw [lv] at this
    refine ⟨y₆.full j (all j) (decide_eq_true u) (by rw [lv]; exact Nat.lt_succ_self 5), by rw [rs, (mem_filter.1 u).2]; simp [ρs, r₁], (j, key', S₂.v j), ?_, rfl, rfl, rfl, rfl⟩
    revert this; rcases A₆ j with c | c <;> intro this
    exacts [absurd this.1 (show ¬ 6 < 3 by decide), M.core m₆ ▸ this.2.2.1 le_rfl]
  · obtain ⟨p, m⟩ := sp₅ j (List.mem_finRange j)
    exact ⟨_, y₆.same.2.2.1 ▸ m, rfl, rfl, rfl, decide_eq_true_iff⟩
theorem approved : Wit.ResharesApproved := approved_of Mach.machine2
end MoulinMajority.ByteMove.Hand
