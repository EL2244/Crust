import MoulinHelped.Proof.ByteCountWire
import MoulinHelped.Witness.OnBytes.RunBytesLap
open MoulinHelped.ByteMove.Run.OnBytes
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does keyOf)
namespace OnBytes
variable {tab : Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes}

theorem first_round {g T B rid wd key v} (u : KeyRun g T B rid wd key v) {L : Low Below g h} {w m} (b : Begun tab L pk 3 w m) :
    ∃ κ A q p ν ct, let S : Script := ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩
      S.Ok ∧ (∀ i, (ν i).length = 64) ∧ Round S ct tab L pk 0 ∅ w m := by
  obtain ⟨b1, b2, b3, b4, -, b6, b7, b8, b9, b10, b11⟩ := b
  have lk (j : Sit) : ∃ l, w.links[j.val]? = some l := ⟨_, List.getElem?_eq_getElem (b4 ▸ j.2)⟩
  choose lk hl using lk
  have seat (j) : (lk j).party = j := Fin.ext (b11 _ _ (hl j)).1
  obtain ⟨κ, A, q, p, ok⟩ := script_of u fun j => (lk j).nonce
  have zero (j) : B 0 j = {} ∧ p 0 j = .send {} ((tK.plan.party tK j).cont.getD fun _ _ => .fail) := by
    obtain ⟨m, k, a, -, c, -⟩ := ok.early 0 (by omega) j
    have e : p 0 j = .send {} _ := ok.first j
    cases a.symm.trans e
    exact ⟨(c ⟨0, 0, 0⟩ ⟨fun h => by omega, fun h => by omega⟩).symm, e⟩
  refine ⟨κ, A, q, p, _, fun j i => ((lk j).sent i).1, ok, fun i => (b11 _ _ (hl i)).2.2.2.2.2.2.2.2.2.2.1, b1, b2, b4,
    ⟨⟨fun j => .inl j.val, ⟨⟨b7, .inl b8, b9, fun a m => ?_, by rw [b6]; simp [GameState.init]⟩, fun _ _ e => Fin.ext (Sum.inl.inj e), fun j => ?_⟩,
      fun j => ⟨_, hl j, ?_⟩⟩, fun c l e _ => (b11 c l e).1.symm⟩, by simp [b3], fun j e => by simp [lvl] at e⟩
  · obtain ⟨c, e⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨j, -, rfl⟩ := b10 c a e; rfl
  · refine ⟨⟨by simp [lvl], _, List.getElem?_eq_getElem (b9 ▸ j.2), ?_⟩, fun e => by simp [lvl] at e⟩
    obtain ⟨i, e, a⟩ := b10 _ _ (List.getElem?_eq_getElem (b9 ▸ j.2 : j.val < _))
    obtain rfl : i = j := Fin.ext e
    rw [a]
    exact ⟨rfl, rfl, fun e => by simp [lvl] at e, fun e => by simp [lvl] at e, rfl, _, _, (zero i).2, rfl,
      congrArg (fun y : Message Tri => some (({} : Outgoing Tri (PartyState Tri)), y)) (zero i).1.symm⟩
  · obtain ⟨-, r2, r3, r4, r5, r6, r7, r8, r9, r10, -, r12, r13, r14⟩ := b11 _ _ (hl j)
    exact ⟨⟨seat j, r2, r3, r6, r7, r8, rfl, fun e => by simp [lvl] at e, r14⟩, r4, r5, fun _ => ⟨r10, r9.trans (zero j).1.symm⟩,
      fun _ => ⟨r13, fun i ne => ⟨rfl, r12 i (by rwa [seat j])⟩⟩⟩
def Whole' (P : (S : Script) → Low Below S.g h → Prop) : Prop := ∃ (S : Script) (L : Low Below S.g h) (ct : Sit → Sit → Bytes),
  Wit.Fair kit tab ∧ Sound tab L ∧ Keys pk ∧ S.key.committee = 0 ∧ Steps S L ∧ (∀ parts, hashOf h "rid" parts = List.ofFn S.rid) ∧
    (∀ i, (S.ν i).length = 64) ∧ P S L ∧ ∀ n ≤ 31, ∃ w m, Round S ct tab L pk n ∅ w m
def Ends {g} (L : Low Below g h) : Prop := ∀ (l : Link Tri) m e keys d z, l.runBelow = .inl e → Does g (.abort e) (L.core m) (.disclosed keys d) z →
  (∀ x ∈ l.seeds, L.named m x) → (∀ i ∈ l.task.partners l.party, L.named m (l.runs i)) →
  ∃ y m', L.act (.abort l) m (some y) m' ∧ y.length = 64 * (l.seeds.length + (l.task.partners l.party).length)
theorem whole (W : Walks) (M : Machine) (V : KeyValues) : ∃ tab h pk, Whole' (tab := tab) (h := h) (pk := pk) fun _ L => Ends L := by
  obtain ⟨g, T, B, rid, wd, key, v, u, -⟩ := V
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id u
  obtain ⟨tab, h, L, fair, hr, sd, -, ⟨pk, m, f, ky, c, rm⟩, s1, s2, s3⟩ := M.2 g T rid wd pl wide
  obtain ⟨w, m, b⟩ := begun W sd ky ⟨_, [], f, .nil _⟩ c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round u b
  exact ⟨tab, h, pk, ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩, L, ct, fair, sd, ky, home, ⟨s1, s2⟩, hr, nu, s3, rounds ct W sd (lap_fit ct _ ok ⟨s1, s2⟩ hr nu) ⟨w, m, r⟩⟩
theorem honest_all : Tri.members 0 \ Tri.corrupt = univ := by rw [on_zero]; exact sdiff_empty
theorem stop_eq {k : Kit Tri} {w : Wires Tri} {c l} (e : w.links[c]? = some l) (op : l.isOpen) : w.answer k (.abort c) =
    .ask (.abort l) fun y => .ret (y, { w with links := w.links.set c { l with isOpen := false } }) := by
  show act k (.abort c) w = _
  simp only [act]
  rw [Byte.wc_bind_eq]
  show (_ : W Tri Bytes) w = _
  simp only [e, need', op, if_true]
  show Prog.ask _ _ = _
  congr 1; funext y; cases y <;> rfl
end OnBytes
open MoulinHelped.ByteMove.Run.OnBytes

theorem dealt_of (W : Walks) (M : Machine) (V : KeyValues) : Wit.Dealt := by
  obtain ⟨tab, h, pk, S, L, ct, fair, -, -, -, -, -, -, -, r⟩ := Run.OnBytes.whole W M V
  obtain ⟨w, m, a, -, -, ⟨⟨A, -, q⟩, -⟩, -⟩ := r 3 (by omega)
  refine ⟨Tri, kit, tab, pk, _, 0, M.1, fair, a, by rw [honest_all]; exact ⟨⟨0, by decide⟩, mem_univ _⟩, fun j _ => ?_⟩
  obtain ⟨l, hl, wt, -, -, op, -⟩ := q j
  exact ⟨l, List.mem_of_getElem? hl, wt.1, wt.2.1, wt.2.2.2.1, (wt.2.2.2.2.2.2.2.1 (by simp [lvl])).2.2, (op fun c => c.2).1⟩
theorem stores_of (W : Walks) (M : Machine) (V : KeyValues) : Wit.Stores := by
  obtain ⟨tab, h, pk, S, L, ct, fair, -, -, home, -, -, -, -, r⟩ := Run.OnBytes.whole W M V
  obtain ⟨w, m, a, -, -, ⟨⟨A, -, q⟩, -⟩, -, rc⟩ := r 31 le_rfl
  refine ⟨Tri, kit, tab, pk, _, 0, M.1, fair, a, by rw [honest_all]; exact ⟨⟨0, by decide⟩, mem_univ _⟩, fun j _ => ?_⟩
  obtain ⟨l, hl, wt, -⟩ := q j
  obtain ⟨keys, mx⟩ := rc j rfl
  exact ⟨_, mx, l, List.mem_of_getElem? hl, rfl, home, wt.1, wt.2.1, (wt.2.2.2.2.2.2.2.1 (by simp [lvl])).2.1.symm⟩
theorem shows_of (W : Walks) (M : Machine) (V : KeyValues) : Wit.Shows := by
  obtain ⟨tab, h, pk, S, L, ct, fair, sd, ky, home, st, hr, nu, en, r⟩ := Run.OnBytes.whole W M V
  obtain ⟨w, m, a, ⟨rfl, ro⟩, len, ⟨⟨A, ⟨b, -, p⟩, q⟩, -⟩, same, rc⟩ := r 31 le_rfl
  let j : Sit := ⟨0, by decide⟩
  let t : Task Tri := .batch univ S.key 4
  have ok : t.Ok := ⟨by show univ ⊆ Tri.members S.key.committee; rw [home, on_zero], ⟨j, mem_univ _⟩,
    ⟨by show Tri.minBatch S.key.committee ≤ #(univ : Finset Sit); rw [home]; exact (card_fin 3).ge, by rw [home]; rfl, by decide⟩,
    le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2
    (let ⟨_, mx⟩ := rc j rfl; ⟨_, mx, decide_eq_true rfl⟩))
  have x1 : x.1 = j := by simpa using List.find?_some hx
  obtain ⟨x2, x3⟩ := same x (List.mem_of_find?_eq_some hx)
  have d : Does S.g (.start j t) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j t, (L.core m).2) :=
    does_start ⟨ok, by simp [t, Task.parties, show Tri.corrupt = ∅ from rfl], by rw [b.2.2.1]; decide, by
      simp only [State.share, t, Task.parties, mem_univ, if_true, Option.isSome_map, List.find?_isSome]
      exact ⟨_, (p j).2 rfl, by simp⟩, fun _ => by
      rw [List.countP_eq_zero.2 fun a m => by simp [b.2.2.2.1 a m, Task.cap, t]]; exact Nat.one_pos⟩
  obtain ⟨y, l, m₁, t₁, c₁, -, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, -, r14, r15, r16⟩ := W.2.1 _ S.g h L w m j _ t _ _
    ⟨ky, ro, .inr ⟨dgOf tK S.ν S.B h (keyTask (yOf h w.pk)) 31, S.key, x.2.2.2, List.length_ofFn, home, by rw [hx, ← x1, ← x2, ← x3], same, rfl, rfl⟩⟩ (fun e => by cases e) d
  rw [b.2.2.1] at r4
  let ν (i : Sit) : Bytes := if i = j then l.nonce else S.ν i
  have mate (i : Sit) : ∃ l', (w.links ++ [l]).find? (fun x => decide (x.party = i ∧ ν i = x.nonce)) = some l' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 (if e : i = j then ⟨l, by simp, by simp [ν, e, r1]⟩ else by
      obtain ⟨l', hl, wt, -⟩ := q i
      exact ⟨l', List.mem_append_left _ (List.mem_of_getElem? hl), decide_eq_true ⟨wt.1, by rw [wt.2.2.2.2.2.2.1]; exact if_neg e⟩⟩))
  choose mt hm using mate
  have hl : (w.links ++ [l])[3]? = some l := by rw [← len]; simp
  obtain ⟨y₂, w₂, m₂, said, l₂, t₂, kp, ⟨⟨bd, rfl⟩, same₂, a₂, ha, wt⟩, -, -, e₂, w₂', -, -, s₂, at₂, op, rn, -⟩ := W.2.2.1 _ S.g h L { w with links := w.links ++ [l] } m₁ t (fun _ _ => {}) ν
    (fun _ _ => []) l.parts (fun i => (mt i).first) 3 j 0 l (fun y z => (∃ b, y = .sent b) ∧ z.2 = (L.core m₁).2 ∧ ∃ a ∈ z.1.runs[3]?,
      a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit)
    (.inr ⟨_, home, rfl⟩) (by show 1 < 20 + 4; decide) (fun i => by simp only [ν]; split_ifs; exacts [r11, nu i]) hl
    ⟨r1, r2, rfl, r6, r7, r8, (if_pos rfl).symm, fun e => by omega, r16⟩ r10 r9 (fun _ i => ⟨_, hm i, rfl, fun e => by cases e⟩)
    fun l' s₁ wt at₁ _ c => by
      have run : ((L.core m).1.begun Task.plan j t).runs[3]? = some ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩ := by
        rw [← b.2.2.1]; simp [World.begun]
      obtain ⟨m', a', c', kp⟩ := st.1 l' (heard t (at' t 0) (fun _ => {}) ν (ridOf ν h l.parts) (some fun i => (mt i).first))
        ⟨fun _ => none, handOf t (at' t 0) (fun _ => {}) j, ∅⟩ s₁ 3 _ _ (at₁.trans r4) (.inr ⟨_, home, wt.2.1⟩) (fun e => by rw [wt.2.2.2.1] at e; cases e)
        (by rw [(wt.2.2.2.2.2.2.2.1 le_rfl).1, ridOf, hr]; simp)
        (by rw [c, c₁]; exact bare_reply run (heard_ok _ _ _ rfl rfl (fun e => by cases e) rfl) (sup_pure _))
      refine ⟨_, m', a', kp, ⟨_, rfl⟩, by rw [c', c₁], ?_⟩
      rw [c']
      exact ⟨_, List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run).1), rfl, by show 4 ≠ 0; decide, by simp [took', Run.send],
        fun y e => by cases e; simp⟩
  rw [same₂, if_neg (lt_irrefl _), r4] at at₂
  obtain ⟨keys, d, z, ds⟩ := does_stop (o := S.g) (s := (L.core m₂).2) ha wt
  obtain ⟨y₃, m₃, a₃, ln⟩ := en l₂ m₂ 3 keys d z at₂ ds (fun x mx => kp.2 x (r15 x (s₂ ▸ mx))) (by rw [w₂'.2.1, w₂'.1]; exact rn)
  have hl₂ : w₂.links[3]? = some l₂ := by rw [e₂]; exact List.getElem?_set_self (by simp [len])
  refine ⟨Tri, kit, tab, w.pk, ((w₂, m₂.1), m₂.2), _, 3, l₂, y₃, M.1, fair, (a.step sd t₁).step sd t₂, hl₂, fun e => ?_,
    answers sd (x := .abort 3) (w' := { w₂ with links := w₂.links.set 3 { l₂ with isOpen := false } }) (m' := m₃) trivial ?_, ln⟩
  · rw [s₂] at e; rw [e, if_pos (by
      have hh : t.holders = univ := rfl
      simp only [Task.rounders, hh, Fin.sort_univ, List.mem_toFinset]
      exact List.mem_of_getElem? (i := 0) (by rw [List.getElem?_take_of_lt (Nat.succ_pos _), List.getElem?_eq_getElem (by rw [List.length_finRange]; decide), List.getElem_finRange]; rfl))] at r14
    cases r14
  · show Approvals.Path _ (w₂.answer kit (.abort 3)) _ _ _
    rw [stop_eq hl₂ ((op _ rfl).2 (.inr (by decide)))]; exact ⟨_, _, a₃, rfl, rfl⟩
end MoulinHelped.ByteMove.Run
