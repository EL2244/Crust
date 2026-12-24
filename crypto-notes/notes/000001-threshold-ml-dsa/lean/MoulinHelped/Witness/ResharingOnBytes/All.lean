import MoulinHelped.Witness.OnBytes.RunBytesDraw
import MoulinHelped.Witness.ResharingOnBytes.BMachTop
import MoulinHelped.Witness.ResharingOnBytes.Hand
import MoulinHelped.Witness.ResharingOnBytes.Rounds
import MoulinHelped.Witness.ResharingOnBytes.ScriptKey
import MoulinHelped.Witness.Spec.ResharingOnBytes
noncomputable section
namespace MoulinHelped.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.Approvals (hashOf keyOf encode_head label_short hashOf_length)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.Walk
open MoulinHelped.ByteMove.Run.OnBytes (Plainly still_answer walk_of)

def hashing (rid₁ rid₂ : Dig) (y : Bytes) : Dig := if ∃ l, y = encode (label "rid" :: version :: [1] :: l) then rid₁
  else if ∃ l, y = encode (label "rid" :: l) then rid₂ else fun _ => y.reverse.getD 64 0
variable {rid₁ rid₂ : Dig}
theorem hash_key (l) : hashOf (hashing rid₁ rid₂) "rid" (version :: [1] :: l) = List.ofFn rid₁ := by rw [hashOf, hashing, if_pos ⟨_, rfl⟩]
theorem hash_hand (l) : hashOf (hashing rid₁ rid₂) "rid" (version :: [3] :: l) = List.ofFn rid₂ := by
  rw [hashOf, hashing, if_neg, if_pos ⟨_, rfl⟩]
  rintro ⟨_, e⟩
  have := (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head (label_short (by decide)) (label_short (by decide)) e).2).2).1
  simp at this
theorem hash_roster (pk ρ) : hashOf (hashing rid₁ rid₂) "cohort" [rosterOf pk ρ] = List.ofFn fun _ : Fin 64 => (.ofNat 256 ρ : Fin 256) := by
  have ne {l l'} (e : encode (label "cohort" :: l) = encode (label "rid" :: l')) : False :=
    absurd (encode_head (label_short (by decide)) (label_short (by decide)) e).1 (by decide)
  rw [hashOf, hashing, if_neg fun ⟨_, e⟩ => ne e, if_neg fun ⟨_, e⟩ => ne e]
  congr 2; funext _
  simp [encode_cons, encode_nil, rosterOf, zeros, ← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append]
variable {tab : Wit.Tab kit} {g : Oracles} {h : Bytes → Dig} {L : Low2 Below g h} {pk : Sit → Bytes}
def Got (tab : Wit.Tab kit) (pk : Sit → Bytes) (w : Wires Tri) (m : Below) : Prop := Wit.Reached kit tab pk ((w, m.1), m.2)
theorem path_snoc {s s' s'' l x r} (p : Wit.Path kit tab s l s') (a : Wit.Answers kit tab s' x r s'') : Wit.Path kit tab s (l ++ [⟨x, r⟩]) s'' := by
  induction p with
  | nil s => exact .cons _ _ _ _ _ _ a (.nil _)
  | cons s x r s' l s'' b _ ih => exact .cons _ _ _ _ _ _ b (ih a)
theorem Got.step (u : ∀ q m r m', L.act q m r m' → (r, m') ∈ (fixed tab (Hop.raise (Wit.handler kit q m))).support) {x w m y w' m'}
    (a : Got tab pk w m) (t : L.Makes x (w, m) y (w', m')) (p : Plainly x := by trivial) : Got tab pk w' m' :=
  let ⟨s₀, _, b, c⟩ := a; ⟨s₀, _, b, path_snoc c (Wit.answers_of_walk kit tab ((w, m.1), m.2) x y w' m' (walk_of u (still_answer kit x p w) t))⟩
theorem act_key : act tK = Tri.members 0 := union_empty _
theorem lead {t : Task Tri} (e : t.holders = Tri.members 0) {j : Sit} (u : t.IsLeader j) : j = st 0 := by
  have : (t.holders \ Tri.corrupt).min = j := u
  exact le_antisymm (min_le_of_eq (by rw [e]; decide) this) (Fin.zero_le _)
theorem cost (key : KeyInfo) : ([st 0, st 1, st 2].map fun j => (targets tK j).length).sum = 6 ∧
    ((List.finRange 6).map fun j => (targets (tH key) j).length).sum = 24 := by
  simp only [targets, at', Task.rounds, List.cons_append, List.getD_cons_zero, List.filter_cons, List.filter_nil, Field.senders, Task.partyList, Task.receiverList,
    Task.parties, Task.receivers, sort0, sort1, sort_empty, apply_ite (List.flatMap _), List.flatMap_cons, List.flatMap_nil, Field.targets]
  exact ⟨by decide, by simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]; rfl⟩
theorem hears_key (j) (u : j ∈ act tK) (n) : Hears tK n j := ⟨fun name a t' x y => by
  have : j ∈ tK.partyList := (mem_sort _).2 (show j ∈ Tri.members 0 from act_key ▸ u)
  refine Linking.Keep.mem_getD (P := fun F => Field.echo name a t' x y ∈ F → j ∈ t') ?_ (by simp)
  simp +contextual [Task.rounds, checkRounds, tagTestRounds, this], fun _ _ _ e => (e rfl).elim⟩
theorem hears_hand (key : KeyInfo) (j n) (u : n < 3 + if j ∈ Tri.members 0 then 0 else 5) : Hears (tH key) n j := by
  have all : j ∈ (tH key).partyList ++ (tH key).receiverList := mem_act.2 (act_hand key ▸ mem_univ j)
  have new : j ∉ Tri.members 0 → j ∈ (tH key).receiverList := fun e => (List.mem_append.1 all).resolve_left fun m => e ((mem_sort _).1 m)
  by_cases e : j ∈ Tri.members 0
  · rw [if_pos e] at u
    interval_cases n <;> constructor <;> simp +contextual [at', Task.rounds, all, -List.mem_append]
  · rw [if_neg e] at u
    refine ⟨fun name a t' x y => ?_, fun _ _ _ _ => e⟩
    interval_cases n <;> simp +contextual [at', Task.rounds, tagTestRounds, all, new e, -List.mem_append]

theorem reshares_of (machine2 : Machine2) : Wit.Reshares := by
  obtain ⟨g, T, B, rid, wd, key, v, K⟩ := keyValues
  obtain ⟨κ, A, q, p, ok₁⟩ := key_ok K
  obtain ⟨-, -, -, ⟨pl, -⟩, wide, home, -⟩ := K
  let rid₂ : Dig := fun i => rid i + 1
  let h := hashing rid rid₂
  obtain ⟨tab, L, M⟩ := machine2.2 g T rid rid₂ wd h pl wide (by simp [List.ofFn_succ, rid₂])
  obtain ⟨pk, m₀, f₀, ky, c₀, r₀⟩ := M.first
  have sd := M.sound
  let y (ρ) := hashOf h "cohort" [rosterOf pk ρ]
  have ne : y 0 ≠ y 1 := by simp only [y, h, hash_roster]; decide
  obtain ⟨m₁, t₁, c₁, k₁⟩ := rosters (L := L.toLow) (w := { pk := pk }) (s := m₀) (.inl rfl) ky (by simp) rfl
  obtain ⟨m₂, t₂, c₂, k₂⟩ := rosters (L := L.toLow) (w := { pk := pk, committees := [(0, rosterOf pk 0, y 0)] }) (s := m₁) (.inr rfl) ky
    (fun x m => by rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_ne_one, fun e => ne (congrArg (hashOf h "cohort" [·]) e)⟩) rfl
  let w₂ : Wires Tri := { pk := pk, committees := [(1, rosterOf pk 1, y 1), (0, rosterOf pk 0, y 0)] }
  have g₂ : Got tab pk w₂ m₂ := (Got.step sd ⟨_, [], f₀, .nil _⟩ t₁).step sd t₂
  have both (w : Wires Tri) (a : w.pk = pk) (b : w.committees = w₂.committees) : Walk.Both h w := by subst a; exact ⟨ky, b, ne⟩
  have on0 (j : Sit) (u : j ∈ Tri.members 0) : [st 0, st 1, st 2][j.val]? = some j := by revert j; decide
  obtain ⟨ls, m₃, g₃, c₃, k₃, n₃, fr⟩ := start_all (L := L) (t := tK) (parts := keyTask (y 0)) (X := fun _ w m => Got tab pk w m) (s := GameState.init.2)
    Witness.make_ok_trio2 (fun _ _ _ _ _ _ _ _ a t => a.step sd t) (fun _ => rfl) rfl [st 0, st 1, st 2] [] w₂ m₂ GameState.init.1 g₂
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
  set S₁ : Sc := ⟨g, tK, T, B, wd, key, κ, _, fun _ => 8, A, q, p, r, [], 3, 8, _, v⟩
  have F : Fit (S := S₁) ν (keyTask (y 0)) Fin.val Fin.val L := ⟨ok, .inl rfl, fun i => by
      simp only [ν]; split_ifs with u; exacts [(fl i u).2.2.2.2.2.2.2.2.2.2.1, List.length_replicate],
    Fin.val_injective.injOn, fun j u n _ => hears_key j u n, fun _ => rfl,
    fun l r p m e y z a b c d e' mk s => M.make l r p m e y z a b c d (e'.trans rid1) mk s, M.next⟩
  let name := dgOf tK ν B h (keyTask (y 0)) 31
  obtain ⟨w₄, m₄, ⟨-, b₄, A₄, -, q₄⟩, g₄, e₄, s₄, l₄, rm₄, rc₄, rc₄'⟩ := run_all (ct := fun j i => ((lk j).sent i).1) F (N := 31)
    (X := fun n D w m => Got tab pk w m ∧ w.pk = pk ∧ w.committees = w₂.committees ∧ w.links.length = 3 ∧ 24 ≤ L.room m ∧
      (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧ ∀ j ∈ act tK, 31 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j)
    (fun n D j w m y w' m' l' hj u hD ⟨a1, a2, a3, a4, a5, a6, a7⟩ mv kp b2 b3 b4 b5 _ _ => ⟨a1.step sd mv, b2.trans a2, b3.trans a3, by simp [b4, a4],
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
      · subst e; have : 31 ≤ n := u.resolve_left (not_not.2 hi); unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ⟨a1, a2, a3, a4, a5, a6, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨_, m₃, mid_start ok (a := Fin.val) c₃ (fun j u => on0 j (act_key ▸ u)) (fun j u => ⟨lk j, hl j u, fl j u, (if_pos u).symm⟩)
      ⟨fun i u => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := ls) (p := fun x => decide (x.party = i ∧ ν i = x.nonce))).2
          ⟨_, List.mem_of_getElem? (hl i u), decide_eq_true ⟨(fl i u).1, if_pos u⟩⟩)
        have a := List.find?_some hx
        obtain rfl : x = lk i := (of_decide_eq_true a).1 ▸ (seats x (List.mem_of_find?_eq_some hx)).2
        exact ⟨_, hx, (fl i u).2.2.2.2.1.trans (zero_add _), (fl i u).2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        fun x m => (seats x m).1⟩ rfl rfl rfl nofun nofun,
      g₃, rfl, rfl, n₃, by have := k₁.1; have := k₂.1; have := k₃.1; omega, nofun, fun j _ c => by simp [lvl] at c⟩
  have lv₄ (j) : S₁.lv 31 ∅ j = 31 := rfl
  have done₄ (j) (u : j ∈ act tK) : (L.core m₄).1.committed.length = 1 ∧ (∀ x ∈ (L.core m₄).1.committed, x.1.1 = tK) ∧ (j, key, v j) ∈ (L.core m₄).2.stored := by
    have := (q₄ j u).1
    rw [lv₄] at this
    revert this; rcases A₄ j with c | c <;> intro this
    · exact absurd this.1 (show ¬ 31 < 23 by decide)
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
  obtain ⟨ls', m₅, g₅, c₅, -, n₅, fr'⟩ := start_all (L := L) (t := tH key) (parts := parts) (X := fun _ w m => Got tab pk w m) (s := s)
    ⟨by show Tri.members 0 ⊆ Tri.members key.committee; rw [home], ⟨st 0, show _ ∈ Tri.members 0 by decide⟩, by show 3 ≤ #(Tri.members 0); decide, by rw [home]; decide, rfl,
      ⟨st 3, by decide⟩⟩ (fun _ _ _ _ _ _ _ _ a t => a.step sd t) (fun j => by
      simp only [State.share]; split_ifs with u
      · rw [Option.isSome_map]; exact List.find?_isSome.2 ⟨_, (done₄ j (act_key ▸ (u : j ∈ Tri.members 0))).2.2, by simp⟩
      · rfl) rfl (List.finRange 6) [] w₄ m₄ z g₄ rfl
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
  choose mt hm using fun i : Sit => Option.isSome_iff_exists.1 ((List.find?_isSome (xs := w₅.links) (p := fun x => decide (x.party = i ∧ ν' i = x.nonce))).2
    ⟨_, List.mem_of_getElem? (at₅ i), decide_eq_true ⟨(fl' i).1, rfl⟩⟩)
  let r' (n) := heard (tH key) (at' (tH key) n) (handB key v n) ν' (ridOf (tH key) ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  have rid2 : ridOf (tH key) ν' h parts = List.ofFn rid₂ := hash_hand _
  let S₂ := handSc g key v r' z.committed
  have ok₂ : S₂.Ok := hand_ok g v (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (done₄ _ u0).1
    (List.lookup_eq_none_iff.2 fun x m => by simpa using fun e : S₂.I = x.1 => nomatch (e ▸ (done₄ _ u0).2.1 x m : S₂.I.1 = tK))
  have F₂ : Fit (S := S₂) ν' parts (fun i => (mt i).first) (fun j => 3 + j.val) L := ⟨ok₂, .inr ⟨key, home, rfl⟩, fun i => (fl' i).2.2.2.2.2.2.2.2.2.2.1,
    fun i _ j _ e => Fin.ext (by simpa using e), fun j _ n u => hears_hand key j n u, fun _ => rfl,
    fun l r p m e y z a b _ d e' mk s => M.hand l key r p m e y z a b d (e'.trans rid2) mk (by
      rw [show (if l.n = passAt S₂.t then S₂.wd l.party else 0) = 0 by split_ifs <;> rfl] at s; exact s), M.next⟩
  let key' : KeyInfo := { key with runNo := 1, committee := 1 }
  let name' := dgOf (tH key) ν' (handB key v) h parts 8
  obtain ⟨w₆, m₆, ⟨-, -, A₆, -, q₆⟩, g₆, o₆, k₆, n₆⟩ := run_all (ct := fun j i => ((lk' j).sent i).1) F₂ (N := 8)
    (X := fun n D w m => Got tab pk w m ∧ (∀ c < 3, w.links[c]? = w₄.links[c]?) ∧ w₄.stored ⊆ w.stored ∧
      ∀ j ∉ Tri.members 0, 8 ≤ lvl n D j → ∃ x ∈ w.stored, x.1 = j ∧ x.2.1 = name' ∧ x.2.2.1 = key')
    (fun n D j w m y w' m' l' hj u hD ⟨a1, a2, a3, a7⟩ mv kp b2 b3 b4 b5 _ _ => ⟨a1.step sd mv,
      fun c v => by rw [b4, List.getElem?_set_ne (by omega)]; exact a2 c v, fun _ m => b5 ▸ List.mem_append_right _ (a3 m), fun i hi c => by
        by_cases e : i = j
        · subst e
          have u : n < 3 + if i ∈ Tri.members 0 then 0 else 5 := u
          rw [lvl_self] at c; rw [if_neg hi] at u
          obtain rfl : n = 7 := by omega
          rw [b5, if_pos (show 7 + 1 = passAt S₂.t + S₂.sto from rfl)]; exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
        · rw [lvl_other e] at c; exact (a7 i hi c).imp fun _ v => ⟨b5 ▸ List.mem_append_right _ v.1, v.2⟩⟩)
    (fun n D j w m u ⟨a1, a2, a3, a7⟩ => ⟨a1, a2, a3, fun i hi c => a7 i hi (by
      by_cases e : i = j
      · subst e
        have : 3 + (if i ∈ Tri.members 0 then 0 else 5) ≤ n := u.resolve_left (not_not.2 (all i))
        rw [if_neg hi] at this; unfold lvl; split_ifs <;> omega
      · rwa [lvl_other e] at c)⟩)
    (fun n w m ⟨a1, a2, a3, a7⟩ => ⟨a1, a2, a3, fun i hi c => a7 i hi (lvl_next n i ▸ c)⟩)
    ⟨w₅, m₅, mid_start ok₂ (a := Fin.val) c₅ (fun j _ => fin j) (fun j _ => ⟨lk' j, at₅ j, fl' j, rfl⟩)
      ⟨fun i _ => ⟨_, hm i, rfl, (fl' i).2.2.2.2.2.2.2.2.2.2.2.2.1⟩, fun x _ => all _⟩ b₄.tables rfl (by rw [z3]; rfl) tasks
      ⟨fun y m _ => ⟨(b₄.recs y m).1, (b₄.recs y m).2.1⟩, fun j u => (done₄ j (act_key ▸ u)).2.2⟩,
      g₅, fun c v => List.getElem?_append_left (by omega), fun _ => id, fun j _ c => by simp [lvl] at c⟩
  refine ⟨Tri, kit, tab, pk, _, key, 1, 1, machine2.1, M.fair, g₆, by rw [home]; decide, by rw [home]; exact ⟨st 0, by decide⟩, ⟨st 3, by decide⟩,
    fun j u => ?_, fun j u => ?_⟩
  · have u : j ∈ act tK := by rw [home] at u; exact act_key ▸ (mem_sdiff.1 u).1
    obtain ⟨x, m, e⟩ := rc₄' j u le_rfl
    obtain ⟨-, l, hl, wt, -⟩ := q₄ j u
    have j3 : j.val < 3 := l₄ ▸ (List.getElem?_eq_some_iff.1 hl).1
    exact ⟨x, k₆ m, l, List.mem_of_getElem? ((o₆ _ j3).trans hl), e, (rc₄ x m).2, wt.1, home ▸ wt.2.1,
      (rc₄ x m).1.trans (wt.2.2.2.2.2.2.2.1 (by rw [lv₄]; decide)).2.1.symm⟩
  · have u' : j ∉ Tri.members 0 := by revert u; revert j; decide
    obtain ⟨x, m, e, e₁, e₂⟩ := n₆ j u' le_rfl
    obtain ⟨-, l, hl, wt, -⟩ := q₆ j (all j)
    have lv : S₂.lv 8 ∅ j = 8 := by show min 8 (3 + if j ∈ Tri.members 0 then 0 else 5) = 8; rw [if_neg u']; rfl
    rw [lv] at wt
    exact ⟨x, m, l, List.mem_of_getElem? hl, e, e₂, wt.1, home ▸ wt.2.1, e₁.trans (wt.2.2.2.2.2.2.2.1 (by decide)).2.1.symm⟩
theorem reshares : Wit.Reshares := reshares_of Mach.machine2
end MoulinHelped.ByteMove.Hand
