import Refine.RangeKeys.Proof.Game.Shares
/-! # Rounds 1, 2, 5, 6 and 7 play the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G}

theorem bind_ok {ε α β : Type} {r : Except ε α} {f : α → Except ε β} {b : β} (h : (r >>= f) = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem reqAfter_other (q : ℕ → Option (Request F.G)) {x : Local} (hx : ∀ z, x ≠ .signer z) (c y) : reqAfter q x c y = q := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
theorem knownAfter_other (q) {x : Local} (hx : ∀ z, x ≠ .signer z) (c y) : knownAfter O F.g q x c y = q := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
/-- A step of key generation: a refusal ends the process and leaves the game as it is. -/
theorem follows_next {α : Type} {x : Local} {c : Call} (hx : ∀ z, x ≠ .signer z) (hc : ∀ z, c ≠ .answer z) {f : α → Local}
    {r : Except Abort (α × Bytes)} (e : step O F.g x c = next f r)
    (h : ∀ y reply, r = .ok (y, reply) → ∃ s', Moved κ l s s' ∧ Plays (W.after κ l x (f y)) κ l s' (f y) ∧
      ((s'.1.proc κ l).req = (s.1.proc κ l).req ∧ (s'.1.proc κ l).known = (s.1.proc κ l).known) ∧ Said W κ l s O s' reply x c (f y)) : Follows W κ l s O x c := by
  simp only [Follows, e, reqAfter_other _ hx, knownAfter_other _ hx]
  cases r with
  | error k => exact ⟨s, .refl s, trivial, ⟨rfl, rfl⟩, by cases c <;> first | rfl | exact absurd rfl (hc _)⟩
  | ok y => exact h y.1 y.2 rfl

theorem follows_hello (h : Plays W κ l s .idle) {me seed lasting} (fair : Fair W κ l s O .idle (.hello me seed lasting)) :
    Follows W κ l s O .idle (.hello me seed lasting) := by
  refine follows_next nofun nofun rfl fun y reply e => ⟨s, .refl s, ⟨?_, h⟩, ⟨rfl, rfl⟩, rfl⟩
  unfold hello at e; split at e
  · cases e
  · obtain ⟨k, -, e⟩ := bind_ok e; cases e; exact fair
theorem follows_join {x : Greeted} (h : Plays W κ l s (.greeted x)) {id sh τ lives seed lasting rnd}
    (fair : Fair W κ l s O (.greeted x) (.join id sh τ lives seed lasting rnd)) :
    Follows W κ l s O (.greeted x) (.join id sh τ lives seed lasting rnd) := by
  refine follows_next nofun nofun rfl fun y reply e => ⟨s, .refl s, ?_, ⟨rfl, rfl⟩, rfl⟩
  unfold Greeted.join at e
  dsimp only at e
  split_ifs at e
  obtain ⟨k, -, e⟩ := bind_ok e; cases e; exact ⟨fair, h.1, h.2⟩

/-- A list of distinct numbers of parties is an embedding. -/
theorem embed {n N : ℕ} {S : List ℕ} (hl : S.length = n) (hd : S.Nodup) (hr : ∀ i ∈ S, 1 ≤ i ∧ i ≤ N) :
    ∃ E : Fin n ↪ Fin N, S = List.ofFn fun i => (E i).val + 1 := by
  subst hl
  refine ⟨⟨fun i => ⟨S[i] - 1, by have := hr _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin]; omega⟩, fun i j e => ?_⟩, ?_⟩
  · have a := hr _ (List.getElem_mem i.isLt); have b := hr _ (List.getElem_mem j.isLt)
    have e := congrArg Fin.val e
    simp only [Fin.getElem_fin] at e
    exact Fin.ext ((List.Nodup.getElem_inj_iff hd).1 (by omega))
  · refine List.ext_getElem (by simp) fun i h _ => ?_
    have := hr _ (List.getElem_mem h)
    simp only [List.getElem_ofFn, Embedding.coeFn_mk, Fin.getElem_fin]; omega
theorem rising_nodup {g : Group} {S : List ℕ} (h : g.Rising S) : S.Nodup := h.1.imp Nat.ne_of_lt

theorem follows_echoDeal (hF : F.Ok) (hl : l ∉ F.G.C) {x : Checked} (h : Plays W κ l s (.checked x)) (req : Bytes) :
    Follows W κ l s O (.checked x) (.echoDeal req) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  dsimp only at e
  split_ifs at e with c1 c2
  cases e
  simp only [not_or, not_lt, not_not, not_exists, not_and] at c2
  obtain ⟨len, ris, full⟩ := c2
  generalize numbers (req.drop 32) = S at *
  generalize dig O "range-keys/deal" _ = dl
  obtain ⟨-, -, -, hN, -, -, hΛ, hk, hy, -⟩ := id hF
  have sz := sizes hF.1 hF.2.1
  have srt := fun i => sort_facts (O := F.O) hF.1 hF.2.1 dl i
  have kept : ∀ i n, F.sh.keyLots ≤ (sort F.O F.g F.sh dl i).kept.getD n F.sh.keyLots ∧
      (sort F.O F.g F.sh dl i).kept.getD n F.sh.keyLots < F.sh.lots F.g := fun i n => by
    by_cases c : n < (sort F.O F.g F.sh dl i).kept.length
    · rw [List.getD_eq_getElem _ _ c]; exact (srt i).2.2.2.2.2.1 _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ (not_lt.1 c)]; unfold Shape.lots; omega
  let p := s.1.proc κ l
  let d : _root_.RangeKeys.Deal F.G := ⟨Finset.univ.filter fun i => i.val + 1 ∈ S, fun i => if i.val + 1 ∈ S then (p.got i).getD 0 else 0,
    fun i => ⟨(sort F.O F.g F.sh dl (i.val + 1)).key, by have := (srt (i.val + 1)).1; rw [hΛ]; unfold Shape.lots; omega⟩,
    fun i n => ⟨_, hΛ ▸ (kept (i.val + 1) n).2⟩⟩
  have mem : ∀ i, i ∈ d.counted ↔ i.val + 1 ∈ S := fun i => by simp [d]
  have got : ∀ i ∈ d.counted, x.held.points[i.val]! ≠ [] ∧ p.got i = some (d.cm i) ∧ x.held.digests[i.val]! = joinDigs (d.cm i) :=
    fun i hi => by
      have hi := (mem i).1 hi
      obtain ⟨-, -, cm, a, b⟩ := h.2.1 i (full _ hi)
      have : d.cm i = cm := by simp only [d, if_pos hi, show p.got i = some cm from a, Option.getD_some]
      exact ⟨full _ hi, this ▸ a, this ▸ b⟩
  have ok : d.Ok := by
    refine ⟨?_, fun i => ⟨hk ▸ (srt _).1, fun n => hk ▸ (kept _ n).1, fun n hn m hm e => ?_⟩⟩
    · obtain ⟨E, hE⟩ := embed (N := F.G.N) rfl (rising_nodup ris) (hN ▸ ris.2)
      have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := d.counted) E
        (fun i _ => (mem _).2 (hE.symm ▸ List.mem_ofFn.2 ⟨i, rfl⟩ :)) E.injective.injOn
      rw [Finset.card_fin] at this
      exact le_trans (by unfold _root_.RangeKeys.Setting.D; rw [hF.f]; exact len) this
    · have k := (srt (i.val + 1)).2.2.2
      have hn : n < _ := k.1 ▸ hy ▸ hn
      have hm : m < _ := k.1 ▸ hy ▸ hm
      have e := congrArg Fin.val e
      simp only [d, List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hm] at e
      exact (List.Nodup.getElem_inj_iff k.2.1).1 e
  have dealIs : DealIs (F := F) ⟨x.session, x.held, S, dl⟩ d :=
    ⟨ok, fun i => ⟨mem i, fun hi => ⟨(got i hi).1, (got i hi).2.2⟩, fun hi => if_neg (mt (mem i).2 hi), rfl, fun _ => rfl⟩⟩
  let s₁ := s.1.put κ l { p with deal := some d }
  have hp : s₁.proc κ l = { p with deal := some d } := _root_.RangeKeys.put_same ..
  refine ⟨(s₁, s.2), .of_next (.deal d h.2.2.1 ok fun i hi => (got i hi).2.1), ⟨d, ⟨h.1, ?_, ris, dealIs, by rw [hp]⟩, ?_⟩, by rw [hp]; exact ⟨rfl, rfl⟩,
    d, dealIs, serves hl ?_⟩
  · simp only [Got, hp]; exact h.2.1
  · rw [hp]; exact h.2.2.2
  · simp only [act, eval_pure]; rw [if_pos ⟨h.2.2.1, ok, fun i hi => (got i hi).2.1⟩]

theorem sort_congr {sid} (hO : Reads W κ O sid) (deal : Bytes) (i : ℕ) : sort O F.g F.sh deal i = sort F.O F.g F.sh deal i := by
  unfold sort vals; rw [hO.spares]
/-- The values of round 6 read spare lots alone. -/
theorem spot_congr {g : Group} {sh : Shape} {deal : Bytes} {i : ℕ} {v v' : Vals}
    (h : ∀ a ∈ (sort O g sh deal i).spare, cut v (1314 * a) 1314 = cut v' (1314 * a) 1314) :
    spotValues O g sh deal i v = spotValues O g sh deal i v' := by
  have part : ∀ a ∈ (sort O g sh deal i).spare, ∀ b n, b + n ≤ 1314 → cut v (1314 * a + b) n = cut v' (1314 * a + b) n :=
    fun a ha b n hb => by
      have := congrArg (cut · b n) (h a ha)
      simpa only [cut, List.drop_take, List.take_take, List.drop_drop, min_eq_left (show n ≤ 1314 - b by omega)] using this
  unfold spotValues
  generalize (sort O g sh deal i).spare = S at part
  refine congrArg₂ _ (List.flatMap_congr fun a ha => part a ha 0 17 (by norm_num)) ?_
  · refine List.map_congr_left fun r _ => Finset.sum_congr rfl fun j hj => ?_
    rw [part _ (by rw [getElem!_pos S j (Finset.mem_range.1 hj)]; exact List.getElem_mem _) 17 _ (by norm_num)]
theorem cut_flat {n : ℕ} (σ : Fin n → Op) (v : Fin n → Share) (u : Vals) (a : Fin n) :
    cut (flat σ v ++ u) (1314 * a.val) 1314 = List.ofFn (σ a) ++ List.ofFn (v a).1 ++ List.ofFn (v a).2 := by
  have := a.isLt
  have l : (cut (flat σ v ++ u) (1314 * a.val) 1314).length = 1314 := by rw [cut_length, List.length_append, flat_length]; omega
  refine list_ext! (by simp only [l, List.length_append, List.length_ofFn]) fun k hk => ?_
  rw [l] at hk
  rw [cut_get _ _ _ _ hk, flat_get _ _ _ _ hk]

theorem follows_spares (hF : F.Ok) (hl : l ∉ F.G.C) {x : DealEchoed} (h : Plays W κ l s (.echoed x))
    (hO : Reads W κ O x.session.sid) {tags : Bytes} (fair : Fair W κ l s O (.echoed x) (.spares tags)) :
    Follows W κ l s O (.echoed x) (.spares tags) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, hh, e⟩ := bind_ok e
  cases e
  obtain ⟨d, ech, blank⟩ := h
  obtain ⟨inn, got, ris, is, hd⟩ := id ech
  have holds : s.1.HoldsDeal κ l d := ⟨hd, hd ▸ quorum_of_hold hF hl inn.2 hh fair rfl⟩
  obtain ⟨E, hE⟩ := embed (N := F.G.N) rfl (rising_nodup ris) (hF.2.2.2.1 ▸ ris.2)
  let v : Party F.G → Fin F.G.Λ → Share × Pair × Op := fun i b =>
    if i ∉ F.G.C ∧ d.Spare i b then needs W (.spare (κ, i, b) l) else 0
  let σ : Party F.G → Fin F.G.Λ → Op := fun i b => if i ∉ F.G.C ∧ d.Spare i b then Full.poly (seedOf W.T (κ, i, b)) l else 0
  refine ⟨s, .refl s, ⟨d, ech, holds, blank⟩, ⟨rfl, rfl⟩, rfl, v, σ, serves (s₁ := s.1) hl ?_, ?_, List.ofFn E,
    by rw [List.map_ofFn]; exact hE, ?_⟩
  · simp only [act, hd, if_pos holds, eval_bind]
    rw [eval_each (v := v) fun i => eval_each fun b => by simp only [v]; split <;> rfl]; rfl
  · simp only [Does, Full.host, hd, if_pos (And.intro hl holds), eval_map]
    rw [eval_each (v := σ) fun i => eval_each fun b => by simp only [σ]; split <;> rfl]; rfl
  · conv_lhs => rw [hE, List.ofFn_eq_map, List.flatMap_map]
    rw [List.ofFn_eq_map, List.flatMap_map, inn.1]
    refine congrArg pack (List.flatMap_congr fun j _ => ?_)
    have hc : E j ∈ d.counted := (is.2 _).1.2 (hE.symm ▸ List.mem_ofFn.2 ⟨j, rfl⟩ :)
    rw [Nat.add_sub_cancel, (got _ ((is.2 _).2.1 hc).1).1, held]
    split
    · rfl
    rename_i c
    refine spot_congr fun a ha => ?_
    have srt := sort_facts (O := F.O) hF.1 hF.2.1 x.deal ((E j).val + 1)
    rw [sort_congr hO, srt.2.2.2.2.2.2] at ha
    obtain ⟨b, rfl⟩ : ∃ b : Fin F.G.Λ, b.val = a := ⟨⟨a, hF.2.2.2.2.2.2.1 ▸ ha.1⟩, rfl⟩
    have sp : d.Spare (E j) b := ⟨hc, fun e => ha.2.1 (e ▸ (is.2 _).2.2.2.1), fun n hn e => ha.2.2 (by
      have hn : n < _ := srt.2.2.2.1 ▸ hF.2.2.2.2.2.2.2.2.1 ▸ hn
      rw [e, (is.2 _).2.2.2.2 n, List.getD_eq_getElem _ _ hn]; exact List.getElem_mem _)⟩
    rw [holding, cut_flat, ← List.append_nil (flat _ _), cut_flat]
    simp only [v, σ, if_pos (And.intro c sp)]; rfl

theorem follows_echoPlan (hF : F.Ok) (hl : l ∉ F.G.C) {x : DealEchoed} (h : Plays W κ l s (.spared x)) (req : Bytes) :
    Follows W κ l s O (.spared x) (.echoPlan req) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨z, hz, e⟩ := bind_ok e
  cases e
  obtain ⟨d, ech, holds, blank⟩ := h
  obtain ⟨inn, got, ris, is, hd⟩ := id ech
  unfold readPlan at hz
  dsimp only at hz
  split_ifs at hz with c1 c2
  cases hz
  obtain ⟨kr, pn, kp, pc⟩ := c2
  have hN := hF.2.2.2.1
  have kl : (numbers (cut req 4416 (F.g.f + 1))).length = F.G.D := by
    unfold _root_.RangeKeys.Setting.D; rw [hF.f, numbers, List.length_map, cut_length]; omega
  generalize numbers (cut req 4416 (F.g.f + 1)) = K at *
  generalize numbers (cut req (4416 + (F.g.f + 1) + 1) _) = P at *
  obtain ⟨EK, hK⟩ := embed (N := F.G.N) kl (rising_nodup kr) (hN ▸ kr.2)
  have pl : P.length = P.length - 1 + 1 := by
    have : 0 < P.length := List.length_pos_of_mem (kp _ (List.getElem_mem (show 0 < K.length from kl ▸ Nat.succ_pos _)))
    omega
  obtain ⟨EP, hP⟩ := embed (N := F.G.N) pl pn fun i hi => hN ▸ ris.2 i (pc i hi)
  let π : GamePlan F := ⟨d, _, EP, EK, bodyOf req⟩
  have ok : π.Ok := ⟨fun i => (is.2 _).1.2 (pc _ (by rw [hP]; exact List.mem_ofFn.2 ⟨i, rfl⟩)), fun i => by
    have := kp _ (show (EK i).val + 1 ∈ K by rw [hK]; exact List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [hP] at this
    obtain ⟨j, e⟩ := List.mem_ofFn.1 this
    exact ⟨j, Fin.ext (Nat.succ_injective e)⟩⟩
  let p := s.1.proc κ l
  let s₁ := s.1.put κ l { p with plan := some π }
  have hp : s₁.proc κ l = { p with plan := some π } := _root_.RangeKeys.put_same ..
  refine ⟨(s₁, s.2), .of_next (.plan π blank.1 holds ok), ⟨π, by rw [hp]; rfl, ⟨inn, ?_, ris, is, by rw [hp]; exact hd⟩,
    ⟨ok, is.1, hP, hK, rfl⟩, by rw [hp]; exact blank.2⟩, by rw [hp]; exact ⟨rfl, rfl⟩, π, is, ⟨ok, is.1, hP, hK, rfl⟩, serves hl ?_⟩
  · simp only [Got, hp]; exact got
  · simp only [act, eval_pure]; rw [if_pos ⟨blank.1, holds, ok⟩]

end Refine.RangeKeys.Bridge
