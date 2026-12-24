import Refine.RangeKeys.Proof.Game.Decide
import Refine.RangeKeys.Proof.Game.Linear
/-! # Round 3 plays the game -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {O : Oracles} {s : State F.G}

/-- The parts of a dealing. -/
theorem dealing_ok {g : Group} {sh : Shape} {sid : Bytes} {i : ℕ} {P parts seed lasting} {d : Dealing}
    (h : dealing O g sh sid i P parts seed lasting = .ok d) :
    let fresh := vals O "range-keys/dealer" (seed ++ lasting) (32 * g.n) (17 * sh.lots g + 8)
    sealAll O g P parts (Refine.Nilas.first (O.g (label "range-keys/dealer") (seed ++ lasting)) (32 * g.n)) = .ok d.keys ∧
    d.lots = formLots O g sh sid i fresh ∧
    d.eks = (g.parties.map fun l => if l ∈ P then keyDig O (keyFor g P parts l) else zeros 64) ∧
    d.rows = baseRows O g sid i (d.lots.flatMap (·.values) ++ cut fresh (17 * sh.lots g) 8) d.keys := by
  obtain ⟨k, hk, h⟩ := bind_ok h
  cases h; exact ⟨hk, rfl, rfl, rfl⟩
theorem lots_eq {g : Group} {sh : Shape} (sid : Bytes) (i : ℕ) (fresh : Vals) {α : Type} (f : Lot → List α) :
    (formLots O g sh sid i fresh).flatMap f =
      (List.ofFn fun a : Fin (sh.lots g) => f (form O g sh sid i a.val (cut fresh (17 * a.val) 17))).flatten := by
  rw [formLots, List.flatMap_map, flatMap_range]
theorem rows_facts {g : Group} (hg : g.Ok) {sh : Shape} {sid : Bytes} {i : ℕ} {P parts seed lasting} {d : Dealing}
    (h : dealing O g sh sid i P parts seed lasting = .ok d) :
    d.rows.length = g.f + 1 ∧ ∀ j < g.f + 1, d.rows[j]!.length = 1314 * sh.lots g + 8 := by
  obtain ⟨-, h1, -, h2⟩ := dealing_ok h
  generalize hf : vals O "range-keys/dealer" _ _ _ = fresh at h1 h2
  have lf : fresh.length = 17 * sh.lots g + 8 := by simp [← hf, vals]
  have : (d.lots.flatMap (·.values) ++ cut fresh (17 * sh.lots g) 8).length = 1314 * sh.lots g + 8 := by
    rw [List.length_append, h1, lots_eq, flatten_length (m := 1314), cut_length]
    · omega
    · intro a
      have := a.isLt
      have k := form_lengths (O := O) hg sh sid i a.val (cut fresh (17 * a.val) 17)
      simp only [Lot.values, List.length_append, List.length_ofFn, k.1, k.2.1, cut_length]; omega
  have len : d.rows.length = g.f + 1 := by rw [h2]; simp [baseRows, base_length]
  refine ⟨len, fun j hj => ?_⟩
  have mem : d.rows[j]! ∈ d.rows := by rw [getElem!_pos d.rows j (len ▸ hj)]; exact List.getElem_mem _
  rw [h2, baseRows] at mem
  rw [h2, baseRows]
  rcases List.mem_cons.1 mem with e | e
  · rw [e, this]
  · obtain ⟨_, -, e⟩ := List.mem_map.1 e
    rw [← e, this]; simp [stream, vals]
theorem set_get {α : Type} (n i j : ℕ) (hi : i < n) (y : List α) :
    ((List.replicate n ([] : List α)).set i y)[j]! = if j = i then y else [] := by
  rw [get_set! _ _ _ _ (by simpa using hi)]
  split
  · rfl
  · by_cases c : j < n
    · simp [c]
    · simp [c]; rfl

/-- The game's moves for a dealing on the game's coins. -/
theorem dealsAs (hF : F.Ok) (hl : l ∉ F.G.C) {x : Joined} (h : Plays W κ l s (.joined x)) (hO : Reads W κ O x.sid)
    {P parts seed lasting} {d : Dealing} (hd : dealing O F.g x.shape x.sid x.me P parts seed lasting = .ok d)
    (by' : DealtBy W κ l d) : ∃ s' cm, DealsAs W κ l s O x d s' ∧ Moved κ l s s' ∧ d.cms = joinDigs cm ∧
      (s'.1.dealt κ l ∧ cm = fun b => (W.T (.g (κ, l, b) (coins W.T (κ, l, b)).op) : Dig × Cover F.G).1) ∧
      s'.1.proc κ l = { s.1.proc κ l with got := update (s.1.proc κ l).got l (some cm) } := by
  obtain ⟨sh, me, nd, ns, got, -⟩ := h
  rw [sh, me] at hd
  obtain ⟨-, h1, -, -⟩ := dealing_ok hd
  obtain ⟨len, rows⟩ := rows_facts hF.1 hd
  generalize hf : vals O "range-keys/dealer" _ _ _ = fresh at h1
  have lf : fresh.length = 17 * F.sh.lots F.g + 8 := by simp [← hf, vals]
  obtain ⟨hg, -, -, hN, -, -, hΛ, hk, -, hb, -⟩ := id hF
  let o : Fin F.G.Λ → Dig × Cover F.G := fun b => needs W (.sealed (κ, l, b))
  have lot : ∀ a : Fin F.G.Λ, let t := form O F.g F.sh x.sid (l.val + 1) a.val (cut fresh (17 * a.val) 17)
      t.cm = List.ofFn (o a).1 ∧ t.body = bodyOfLot a.val (o a).2 := fun a => by
    have ha : a.val < F.sh.lots F.g := hΛ ▸ a.isLt
    obtain ⟨t, ht, e⟩ := by'.1 a
    rw [h1, formLots, List.getElem?_map, List.getElem?_range ha] at ht
    obtain rfl := Option.some.inj ht
    rw [(form_lengths hg ..).1] at e
    have σ : cut fresh (17 * a.val) 17 = List.ofFn (seedOf W.T (κ, l, a)).1 := by
      refine list_ext! (by rw [cut_length, List.length_ofFn]; omega) fun k hk => ?_
      rw [e, ofFn_get _ ⟨k, by rw [cut_length] at hk; omega⟩, opAt, Nat.zero_add]
    have dr := hO.draw l a (seedOf W.T (κ, l, a)).1
    have ky := hO.key l a (coins W.T (κ, l, a)).op
    have nc := hO.nonce l a (coins W.T (κ, l, a)).op
    rw [σ]
    unfold form at dr ⊢
    by_cases c : a.val < F.sh.keyLots
    · simp only [if_pos c] at dr ⊢
      rw [dr.1, dr.2]
      have ky := ky (hk ▸ c)
      refine ⟨congrArg Prod.fst ky, ?_⟩
      rw [bodyOfLot, if_pos (hk ▸ c)]
      refine congrArg _ ((congrArg (· + _) (congrArg Prod.snd ky)).trans ((add_comm _ _).trans ?_))
      show _ = (_root_.RangeKeys.content F.g.a.2 a _ + _).1
      rw [_root_.RangeKeys.content, if_pos (hk ▸ c)]; rfl
    · simp only [if_neg c] at dr ⊢
      rw [dr.1, dr.2, ← hb]
      have nc := nc (hk ▸ not_lt.1 c)
      refine ⟨congrArg Prod.fst nc, ?_⟩
      rw [bodyOfLot, if_neg (hk ▸ c)]
      refine congrArg _ ((congrArg (· + _) (congrArg Prod.snd nc)).trans ((add_comm _ _).trans ?_))
      show _ = (_root_.RangeKeys.content F.g.a.2 a _ + _).2
      rw [_root_.RangeKeys.content, if_neg (hk ▸ c)]; rfl
  have each' : ∀ {α : Type} (f : Lot → List α), d.lots.flatMap f = (List.ofFn fun a : Fin F.G.Λ =>
      f (form O F.g F.sh x.sid (l.val + 1) a.val (cut fresh (17 * a.val) 17))).flatten := fun f => by
    rw [h1, formLots, List.flatMap_map, ← hΛ, flatMap_range]
  let s₁ : _root_.RangeKeys.State F.G := { s.1 with dealt := update s.1.dealt κ (update (s.1.dealt κ) l True) }
  have dl : s₁.dealt κ l := by simp [s₁]
  let p := s.1.proc κ l
  let s₃ := s₁.put κ l { p with got := update p.got l (some fun b => (o b).1) }
  let w := testWeights O F.g F.sh x.sid x.me (d.front O F.g x.sid x.me)
  let u : Party F.G → (Fin F.G.Λ → Op) × (Fin 8 → Fq) := fun j => if j ∈ F.G.C then
    (fun b => Full.poly (seedOf W.T (κ, l, b)) j, Full.poly (W.T (.mask κ l)) j) else 0
  let sc : Party F.G → Fin 8 → Fq := fun j => Full.poly (W.T (.mask κ l)) j +
    weighing F.sam w fun b => (Full.poly (seedOf W.T (κ, l, b)) j, (coins W.T (κ, l, b)).share j)
  have cms : d.cms = joinDigs fun b => (o b).1 := by rw [Dealing.cms, each']; simp only [fun a => (lot a).1]; rfl
  have m1 : Moved κ l s (s₁, s.2) := .of_next .dealt
  have m2 : Moved κ l (s₁, s.2) (s₁, insert (κ, l) s.2) := ⟨.refl _, fun a b n => ⟨rfl, .rfl,
    ⟨fun k => k.resolve_left fun e => n (Prod.mk.inj e), .inr⟩⟩⟩
  have m3 : Moved κ l (s₁, insert (κ, l) s.2) (s₃, insert (κ, l) s.2) := .of_next (.got l _ (got l) fun _ => dl)
  refine ⟨(s₃, insert (κ, l) s.2), _, ⟨(o, fun b j => if j ∈ F.G.C then (coins W.T (κ, l, b)).share j else 0), (s₁, s.2), u, sc,
    (s₁, insert (κ, l) s.2), serves hl ?_, ?_, ?_, serves (s := (s₁, _)) hl ?_, cms, ?_, fun j hj => ?_, ?_⟩,
    (m1.trans m2).trans m3, cms, ⟨dl, rfl⟩, _root_.RangeKeys.put_same ..⟩
  · simp only [act, if_neg nd, eval_bind]
    rw [eval_each (v := o) fun _ => rfl, Option.bind_some, eval_each (v := fun b => (coins W.T (κ, l, b)).share) fun _ => rfl]; rfl
  · simp only [Does, Full.host, if_pos dl, eval_bind]
    rw [eval_each (v := fun b => seedOf W.T (κ, l, b)) fun _ => rfl]; rfl
  · simp only [Does, Full.host, if_pos (And.intro dl ns), eval_bind]
    rw [eval_each (v := fun b => seedOf W.T (κ, l, b)) fun _ => rfl, Option.bind_some,
      eval_each (v := fun b => coins W.T (κ, l, b)) fun _ => eval_route ..]
    simp only [Option.bind_some, _root_.RangeKeys.Full.read, eval_call, eval_pure, sc, w]
  · simp only [act]
    rw [if_pos ⟨hl, dl, got l⟩, eval_bind, eval_each (v := o) fun _ => rfl]; rfl
  · rw [Dealing.bodies, each']; exact congrArg _ (congrArg _ (funext fun a => (lot a).2))
  · have hu : u j = (fun b => Full.poly (seedOf W.T (κ, l, b)) j, Full.poly (W.T (.mask κ l)) j) := if_pos hj
    rw [me, by'.2, hu]; simp only [if_pos hj]; rfl
  · exact atBase_eq hg _ hN len rows w sc fun j => by rw [me, by'.2, ← hΛ]; exact weighing_eq ..

theorem holding_length (hF : F.Ok) (i m : Party F.G) : (holding W.T κ i m).length = F.sh.values F.g := by
  rw [holding, List.length_append, flat_length, List.length_ofFn, Shape.values, hF.2.2.2.2.2.2.1]
/-- What a dealer keeps is in step after the moves of its dealing. -/
theorem plays_close (hF : F.Ok) (hl : l ∉ F.G.C) {x : Joined} (h : Plays W κ l s (.joined x)) {s' : State F.G} {cm}
    (hp : s'.1.proc κ l = { s.1.proc κ l with got := update (s.1.proc κ l).got l (some cm) }) (P keys header) :
    Plays W κ l s' (.dealt (x.close O F.g P keys (holding W.T κ l l) (joinDigs cm) header)) := by
  obtain ⟨sh, me, -, -, got, d0, blank⟩ := h
  have hn : l.val < F.g.n := hF.2.2.2.1 ▸ l.isLt
  refine ⟨⟨sh, me⟩, fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, by rw [hp]; exact d0, by rw [hp]; exact blank⟩
  · simp only [Joined.close, me, Nat.add_sub_cancel, set_get _ _ _ hn] at hi ⊢
    obtain rfl : i = l := Fin.ext (not_not.1 fun k => hi (if_neg k))
    simp only [if_pos, held, if_neg hl, true_and]
    exact ⟨holding_length hF .., cm, by rw [hp]; exact update_self .., rfl⟩
  · simp only [Joined.close, me, Nat.add_sub_cancel, set_get _ _ _ hn, if_neg (Fin.val_ne_of_ne hi)]
  · rw [hp]; exact (update_of_ne hi ..).trans (got i)
theorem follows_deal (hF : F.Ok) (hl : l ∉ F.G.C) {x : Joined} (h : Plays W κ l s (.joined x)) (hO : Reads W κ O x.sid)
    {req seed lasting rnd} (fair : Fair W κ l s O (.joined x) (.deal req seed lasting rnd)) :
    Follows W κ l s O (.joined x) (.deal req seed lasting rnd) := by
  refine follows_next nofun nofun rfl fun y reply e => ?_
  obtain ⟨P, hP, e⟩ := bind_ok e
  obtain ⟨d, hd, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  have by' := fair P (by rw [hP]; rfl) d (by rw [hd]; rfl)
  obtain ⟨s', cm, a, b, c, -, hp⟩ := dealsAs hF hl h hO hd by'
  refine ⟨s', b, ?_, by rw [hp]; exact ⟨rfl, rfl⟩, P, by rw [hP]; rfl, d, by rw [hd]; rfl, a⟩
  rw [c, show pointsAt F.g x.me d.rows x.me = holding W.T κ l l by rw [h.2.1]; exact by'.2 l]
  exact plays_close hF hl h hp ..

end Refine.RangeKeys.Bridge
