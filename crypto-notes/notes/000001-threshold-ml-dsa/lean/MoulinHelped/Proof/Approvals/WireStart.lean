import MoulinHelped.Proof.Approvals.WireSmall
import MoulinHelped.Proof.LinkKeepOpen
noncomputable section
namespace MoulinHelped.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Linking (passAt)
open MoulinHelped.Linking.Keep (openRest seatsOf seats_short points_short card_on)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {I : GameState G → Prop} {s : Wires G} {z : GameState G}

theorem wp_rest (C : Steps o I) (i : Tied o h I s z) {j data parts t keys} (e : decodeParts data = some parts)
    (rd : ∀ l : Link G, l.party = j → l.task = t → l.parts = parts → t.Ok → j ∈ honest t → Reads o h (s, z) l) :
    Wp o h (openRest k s j parts t keys) s z fun r s' z' => Tied o h I s' z' ∧ Wrote o h (.start j data) (s, z) r (s', z') := by
  unfold openRest
  refine wp_down ?_
  rintro c z₁ ⟨rfl, rfl⟩
  refine wp_down fun said z' d => ?_
  obtain ⟨u, v₁, v⟩ := C _ _ _ _ i.core d
  have H : Holds z₁ z' := ⟨fun a x e => by
      cases a with
      | inr a => simpa [runAt, late, v₁] using e
      | inl a =>
        simp only [runAt, Sum.elim_inl] at e ⊢
        rcases v with ⟨-, v⟩ | ⟨-, v, -⟩ <;> rw [v]
        exacts [e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]],
    fun a m n => by
      rcases v with ⟨-, v⟩ | ⟨-, v, -⟩ <;> rw [v] at m
      exacts [m, (List.mem_append.1 m).resolve_right fun m => n (by rw [List.mem_singleton.1 m])],
    by simp [pubs, v₁]⟩
  have no : Tied o h I s z' ∧ Wrote o h (.start j data) (s, z₁) none (s, z') :=
    ⟨inv_same i u H rfl (fun _ => id) i.rosters rfl, ⟨rfl, v₁⟩, .inl ⟨rfl, rfl⟩⟩
  rcases v with ⟨n, -⟩ | ⟨⟨b, rfl⟩, v₂, ok, mj⟩
  · split
    exacts [(n ⟨_, rfl⟩).elim, wp_fail no]
  refine wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => ?_
  refine wp_then (sure := False) (still_mapM' (fun _ => still_bind (still_need _) fun _ _ => still_bind still_sec' fun y _ => ?_) _)
    (fun _ => no) fun sent _ => ?_
  · split
    exacts [still_pure trivial, still_fail]
  have tail : ∀ nonce seeds f, Wp o h (modify (fun s : Wires G => { s with links := s.links ++
      [{ party := j, task := t, parts := parts, runBelow := .inl z₁.1.runs.length, first := z₁.1.runs.length, keys := keys, nonce := nonce,
         seeds := seeds, sent := f }] }) >>= fun _ => Link.put
        { party := j, task := t, parts := parts, runBelow := .inl z₁.1.runs.length, first := z₁.1.runs.length, keys := keys, nonce := nonce,
          seeds := seeds, sent := f } s.links.length (.sent b)) s z'
      fun r s' z' => Tied o h I s' z' ∧ Wrote o h (.start j data) (s, z₁) r (s', z') := by
    intro nonce seeds f
    refine wp_modify (wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun y' b op _ _ _ =>
      ⟨?_, ⟨rfl, v₁⟩, .inr ⟨rfl, _, set_last .., rfl, e, rfl⟩⟩)
    refine inv_push i u H (set_last ..) rfl rfl ?_ ⟨⟨⟨t, []⟩, ?_, rfl, fun _ _ => rfl⟩, fun _ _ _ => ?_, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩, fun n => (n rfl).elim⟩ ((rd { party := j, task := t, parts := parts, runBelow := .inl 0, first := 0, keys := keys } rfl rfl rfl ok mj).keep
        (fun _ => id) (H.pubs ▸ fun _ => id) rfl rfl rfl)
    · simp [runAt, early_length]
    · simp [runAt, v₂, ← early_length]
    · show 0 < passAt t; cases t <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
  dsimp only
  split_ifs
  · exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => wp_then (sure := True) still_sec' (fun n => (n trivial).elim)
      fun _ _ => wp_then (sure := True) (still_mapM' (fun _ => still_sec') _) (fun n => (n trivial).elim) fun _ _ => tail _ _ _
  all_goals first
    | exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => wp_then (sure := True) still_sec' (fun n => (n trivial).elim)
        fun _ _ => wp_then (sure := True) (still_mapM' (fun _ => still_sec') _) (fun n => (n trivial).elim) fun _ _ => tail _ _ _
    | exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim)
        fun _ _ => wp_then (sure := True) (still_mapM' (fun _ => still_sec') _) (fun n => (n trivial).elim) fun _ _ => tail _ _ _
theorem home_find (i : Tied o h I s z) {y ρ} (e₀ : (s.committees.find? fun x => x.2.2 = y).map (·.1) = some ρ) : Home s y ρ ∧ y.length = 64 := by
  obtain ⟨⟨ρ', d, y'⟩, e, rfl⟩ := Option.map_eq_some_iff.1 e₀
  have m := List.mem_of_find?_eq_some e
  obtain rfl : y' = y := by simpa using List.find?_some e
  exact ⟨⟨d, m⟩, (congrArg List.length (i.rosters.1 _ m).1).trans (hashOf_length ..)⟩
theorem short {l : List Bytes} (u : ∀ p ∈ l, p.length ≤ 512) : ∀ p ∈ l, p.length < 2 ^ 100 := fun p m => by have := u p m; omega
theorem keeps_iff (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} {T : Bytes} {j : Party G} (hj : j ∈ S)
    (hK : K.signers = (T.tail.map (·.val)).toFinset) :
    (.ofNat 256 (G.point j) ∈ T.tail ↔ j ∈ (Task.batch S key K : Task G).signers) := by
  have lt : G.point j < 256 := by have := (hG.1 j).2; omega
  simp only [Task.signers, Finset.mem_filter, hj, true_and, hK, List.mem_toFinset, List.mem_map]
  constructor
  · intro u; exact ⟨_, u, by simp [Nat.mod_eq_of_lt lt]⟩
  · rintro ⟨x, u, e⟩
    have : x = .ofNat 256 (G.point j) := Fin.ext (by simp [Nat.mod_eq_of_lt lt, e])
    exact this ▸ u
theorem wp_start (ok : k.Ok) (C : Steps o I) (i : Tied o h I s z) (j data) : Wp o h (MoulinHelped.act k (.start j data)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.start j data) (s, z) r (s', z') := by
  have no : Tied o h I s z ∧ Wrote o h (.start j data) (s, z) none (s, z) := ⟨i, ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  show Wp o h (startRun k j data) s z _
  unfold startRun
  refine wp_get ?_
  split
  swap; · exact wp_fail no
  rename_i version kind K roster seats name more e
  dsimp only
  split
  swap; · exact wp_fail no
  rename_i ρ hρ
  obtain ⟨hm, l3⟩ := home_find i hρ
  have card : #(seatsOf (G := G) ρ seats) ≤ 128 := (card_le_card (filter_subset ..)).trans (card_on ok.1 ρ)
  have held {x} (e : s.stored.find? (fun y => y.2.1 = name ∧ y.2.2.1.committee = ρ ∧ (j ∈ seatsOf ρ seats → y.1 = j)) = some x) :
      x.2.2.1.committee = ρ ∧ name.length = 64 ∧ ∃ j, (j, x.2.2.1) ∈ pubs z := by
    have m := List.mem_of_find?_eq_some e; have p := List.find?_some e; simp only [decide_eq_true_eq] at p
    exact ⟨p.2.1, p.1 ▸ (i.recs _ m).1, (i.recs _ m).2⟩
  have ver : (text "moulin-h-1").length ≤ 512 := by decide
  have kl (rho T) : (keyOf o h rho T).length = 64 := hashOf_length ..
  have inS {t : Task G} {j : Party G} (m : j ∈ honest t) (n : t.receivers = ∅) : j ∈ t.parties := by
    simpa [honest, n] using (mem_sdiff.1 m).1
  split
  · rename_i e1
    refine wp_need no fun ⟨_, e2, e3, e4⟩ => wp_need no fun e5 => wp_rest C i e fun l a b c t m => ⟨b ▸ t, a ▸ b ▸ m, ?_, version, [K], roster, seats, name, ?_⟩
    · have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
      rw [c]; exact short (by simp [e5, ver, l3, e2, this])
    · rw [b, c, e2, show kind = 1 from Fin.ext e1]; exact ⟨rfl, hm⟩
  · rename_i T y x e1 e0
    obtain ⟨h1, h2, h3⟩ := held e0
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) ?_
    rintro _ rfl
    refine wp_need no fun ⟨e4, eT, e6⟩ => wp_need no fun e5 => wp_rest C i e fun l a b c t m => ⟨b ▸ t, a ▸ b ▸ m, ?_, version, [K], roster, seats, name, ?_⟩
    · have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
      have tl := points_short eT
      rw [c]; exact short (by simp [e5, ver, l3, h2, e6, kl, this, tl])
    · rw [b, c, e6, show kind = 2 from Fin.ext e1, a]
      exact ⟨T, .inl rfl, h1 ▸ hm, keeps_iff ok.1 (inS m rfl) rfl⟩
  · rename_i T slots w y x e1 e0
    obtain ⟨h1, h2, h3⟩ := held e0
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) ?_
    rintro _ rfl
    refine wp_need no fun ⟨_, e4, eT, e6⟩ => wp_need no fun e5 => wp_rest C i e fun l a b c t m => ⟨b ▸ t, a ▸ b ▸ m, ?_, version, [K], roster, seats, name, ?_⟩
    · have : seats.length ≤ 512 := e4 ▸ (seats_short card).1
      have tl := points_short eT
      rw [c]; exact short (by simp [e5, ver, l3, h2, e6, kl, this, tl])
    · rw [b, c, e6, show kind = 4 from Fin.ext e1, a]
      exact ⟨T, .inr ⟨_, rfl⟩, h1 ▸ hm, keeps_iff ok.1 (inS m rfl) rfl⟩
  · rename_i new y x e1 e0
    obtain ⟨h1, h2, h3⟩ := held e0
    split
    swap; · exact wp_bind (wp_fail no)
    rename_i ρ' hρ'
    obtain ⟨hm', l6⟩ := home_find i hρ'
    refine wp_then (sure := True) (still_keyHash _) (fun n => (n trivial).elim) ?_
    rintro _ rfl
    refine wp_need no fun ⟨_, e4, e6⟩ => wp_need no fun e5 => wp_rest C i e fun l a b c t m => ⟨b ▸ t, a ▸ b ▸ m, ?_, version, [K], roster, seats, name, ?_⟩
    · have : seats.length ≤ 512 := e4 ▸ (seats_short card).2
      rw [c]; exact short (by simp [e5, ver, l3, h2, e6, kl, this, l6])
    · rw [b, c, e6, show kind = 3 from Fin.ext e1]; exact ⟨new, rfl, h1 ▸ hm, hm', h3⟩
  · exact wp_bind (wp_fail no)
end MoulinHelped.Approvals.Wire
