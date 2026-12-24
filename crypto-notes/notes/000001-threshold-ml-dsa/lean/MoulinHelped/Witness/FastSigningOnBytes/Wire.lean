import MoulinHelped.Witness.SigningOnBytes.Rounds
open Shared.Gauss Moulin.Engine MoulinMajority MoulinHelped.ByteBlame MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteMove.Run.Walk
open MoulinHelped.Approvals (hashOf pubs)
open MoulinHelped.ByteBlame.Road (reply_eq viewing auditing stepping primed after' isList)
open MoulinHelped.ByteMove.Run.Ideal (table code label_ne)
variable {σ : Type} {o : Oracles} {rid : Common.Dig} {L : Low2 σ o (Ideal.table rid)} {w : Wires Tri} {s : σ} {t : Task Tri}

def bf (t : Task Tri) (n : ℕ) : List (Field Tri) := (fastRounds t 1 1).getD n []
def picksOf (y : ℕ → Option Chal) : Bytes :=
  (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat
def factsAt (t : Task Tri) (M : Vals) (c : ℕ → Option Chal) (n : ℕ) (common : Bytes) (w : Vals) : Bytes :=
  if n = 0 then factsOf M (counted [0]).tail w (.testValue c) else if n = 1 then let k := (picksOf c).length / 256
    pack [(false, k)] w ++ cellsOf t (picksOf c) common ++ pack [(true, 8 * k)] w else pack [(false, 4)] w
theorem owes_zero {l : Link Tri} (h : l.owed = 0) (y : Step) : l.owes y = 0 := by
  have o : (Pi.single Output.part l.owed : OutputShares) = 0 := by rw [h, Pi.single_zero]
  have tz (τ) : depositOf l.task τ (0 : OutputShares) = 0 := by funext k; simp [depositOf, skip]
  have e4 : ofCoords (fun _ => 0) = 0 := map_zero ofCoords
  have gz (c gv τ) : testGap l.task c gv τ (0 : OutputShares) = 0 := by simp [testGap, tz, MacField.wide, e4]
  have el {β : Type} [Zero β] (x : Option ℕ) : x.elim (0 : β) (fun _ => 0) = 0 := by cases x <;> rfl
  have nz {β : Type} [Zero β] {n : ℕ} (k) : nth (0 : Fin n → β) k = 0 := by simp [nth]
  unfold Link.owes
  cases y <;> simp only [o, tz, gz] <;> try rfl
  all_goals funext k; simp [byAttempt, ofQ, skip, MacField.narrow, el, nz]
structure BLink (rid : Common.Dig) (t : Task Tri) (M : Vals) (c₀ : ℕ → Option Chal) (ρ : Bytes) (j : Sit) (e n : ℕ) (l : Link Tri) : Prop where
  (seat : l.party = j) (task : l.task = t) (tries : l.attempts = 1) (start : l.start = 19) (n' : l.n = 19 + n) (at' : l.runBelow = .inr e)
  (live : 1 ≤ n → l.live = 1) (short : l.fast = true) (rid' : l.sid = ρ) (dg : l.digest = dgm rid 203)
  (masked : l.masked = M) (owed : l.owed = 0) (picks : (n = 0 → l.picks = (counted [0]).tail) ∧ (n = 1 → l.picks = picksOf c₀))
variable {ρ : Bytes} {M : Vals} {c₀ : ℕ → Option Chal}
theorem BLink.fields {j e n l} (W : BLink rid t M c₀ ρ j e n l) (u : n ≤ 3) : l.fields = bf t n := by
  rw [Link.fields, if_neg (by rw [W.tries]; decide), W.short, if_pos rfl, W.n', W.start, W.task, W.tries, Nat.add_sub_cancel_left, bf]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [rfl, by rw [W.live le_rfl], by rw [W.live (by omega)], by rw [W.live (by omega)]]
theorem bf_last {l : Link Tri} {j e n} (W : BLink rid t M c₀ ρ j e n l) (u : n ≤ 3) : Last l = decide (n = 3) := by
  rw [Last, W.fields u]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [bf, fastRounds, W.short, W.n', W.start]
theorem sign_dgm (l) : hashOf (Ideal.table rid) "sign" l = dgm rid 203 := by
  have : code rid (encode (label "sign" :: l)) = 203 := by
    rw [code, dif_neg fun ⟨_, _, _, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e,
      if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e, if_neg fun ⟨_, e⟩ => label_ne e]
  exact congrArg (fun c => List.ofFn (Ideal.mark rid c)) this
theorem small' (rid m : Bytes) (hr : rid.length = 64) (hm : m.length < 2 ^ 100) :
    decodeParts (encode [rid, counted [0], m, [1]]) = some [rid, counted [0], m, [1]] := decode_encode _ <| by
  have big : 2 ^ 101 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine (encode_length_le _ fun p u => ?_).trans_lt ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl <;> refine lt_trans ?_ big
    exacts [by omega, by decide, by omega, by decide]
  · have : (counted [0]).length = 2 := rfl
    have two : ([1] : Bytes).length = 1 := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, this, two]
    have h1 : 256 + 64 + (256 + 2 + (256 + m.length + (256 + 1 + 0))) < 2 ^ 101 := by clear big; omega
    exact h1.trans big
theorem brief_opens {c l e m b z j} (hl : w.links[c]? = some l) (ha : l.runBelow = .inr e) (hr : l.sid.length = 64) (hm : m.length < 2 ^ 100)
    (seat : l.party = j) (task : l.task = t) (n19 : l.n = 19) (t0 : l.attempts = 0) (mk : l.masked = M) (ow : l.owed = 0)
    (d : ∀ (l' : Link Tri) s₁, l'.task = t → l'.digest = dgm rid 203 → L.core s₁ = L.core s → ∃ s₂, L.act (.fastSign l' e [0] m) s₁ (.sent b) s₂ ∧ L.core s₂ = z) :
    ∃ y l' s', L.Makes (.sign c (encode [l.sid, counted [0], m, [1]])) (w, s) (some y) ({ w with links := w.links ++ [l'] }, s') ∧ L.core s' = z ∧
      BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen := by
  suffices Can L.toLow (act kit (.sign c (encode [l.sid, counted [0], m, [1]]))) w s fun _ w' s' => ∃ l', w' = { w with links := w.links ++ [l'] } ∧
      L.core s' = z ∧ BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen from
    let ⟨y, _, s', p, l', a, c⟩ := this; ⟨y, l', s', a ▸ p, c⟩
  refine can_get ?_
  rw [hl]; dsimp only
  rw [small' _ _ hr hm, ha]; dsimp only
  refine can_need ⟨rfl, by decide, Or.inl rfl, t0, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩ (can_down (L.seen s) ?_)
  refine can_calm0 (calm_hash _ _) fun dg s₂ c₂ _ e' => ?_
  let l₁ : Link Tri := { l with runBelow := .inr (stepsOf (L.core s)).length, digest := dg, start := l.n, attempts := (counted [0]).tail.length, live := 0, picks := if (1 : Fin 256) = 1 then (counted [0]).tail else [], fast := decide ((1 : Fin 256) = 1) }
  have W : BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l₁ := ⟨seat, task, rfl, n19, n19, by simp [l₁, stepsOf], nofun, rfl, rfl, e'.trans (sign_dgm _), mk, ow, fun _ => rfl, nofun⟩
  obtain ⟨s₁, a₁, c₁⟩ := d l₁ s₂ task W.dg c₂
  rw [if_pos rfl]
  refine can_down a₁ (can_set (can_put2 _ _ _ fun _ b' op s₃ c₃ _ v => ?_))
  obtain ⟨rfl, rfl, -⟩ := v b rfl
  exact ⟨{ l₁ with last := b', isOpen := !Last l₁ }, congrArg (fun x => { w with links := x }) (set_last ..), c₃.trans c₁,
    ⟨W.1, W.2, W.3, W.4, W.5, W.6, W.7, W.8, W.9, W.10, W.11, W.12, W.13⟩, rfl, (congrArg (!·) (bf_last W (by omega))).trans rfl⟩
def bmove (t : Task Tri) (B : ℕ → Sit → Message Tri) (c n : ℕ) (j : Sit) : ByteMove Tri :=
  .reply c (commonOf t (bf t n) (B n) fun _ => zeros 64) (privateOf t (bf t n) (B n) (fun _ _ => []) j)
def sealedOf (t : Task Tri) (M : Vals) (c₀ : ℕ → Option Chal) (ρ : Bytes) (B : ℕ → Sit → Message Tri) (n : ℕ) : Broadcast Tri :=
  let r := heard t (bf t n) (B n) (fun _ => zeros 64) ρ none
  marked (some (factsAt t M c₀ n (commonOf t (bf t n) (B n) fun _ => zeros 64) r.sum)) r
theorem brief_reply (k : Script.Kind t) {B : ℕ → Sit → Message Tri} {c j e n l} {Q : GameState Tri → Prop} (u : n < 3) (hl : w.links[c]? = some l)
    (W : BLink rid t M c₀ ρ j e n l) (op : l.isOpen) (last : l.last = B n j)
    (pk : ∀ r s₁, L.core s₁ = L.core s → ∃ y, L.act (.peek e r) s₁ y s₁ ∧ (n = 0 → r = heard t (bf t n) (B n) (fun _ => zeros 64) ρ none → y = .testValue c₀))
    (step : ∀ (l' : Link Tri) s₁ p, l'.runBelow = .inr e → l'.fast = true → l'.extra = 0 → l'.task = t → l'.digest = dgm rid 203 → L.core s₁ = L.core s → ∃ s₂,
      L.act (.step l' (sealedOf t M c₀ ρ B n) p) s₁ (.sent (B (n + 1) j)) s₂ ∧ Q (L.core s₂) ∧
      (L.core s₂).2.runs.length = (L.core s).2.runs.length ∧ (L.core s₂).2.stored = (L.core s).2.stored ∧ ∃ x ∈ (stepsOf (L.core s₂))[e]?,
        if n + 1 = 1 then x = .testValue c₀ ∧ (List.range 32).countP (c₀ · ≠ none) = 1 else ∀ y, x ≠ .testValue y) :
    ∃ y l' s', L.Makes (bmove t B c n j) (w, s) (some y) ({ w with links := w.links.set c l' }, s') ∧ Q (L.core s') ∧ BLink rid t M c₀ ρ j e (n + 1) l' ∧
      l'.last = B (n + 1) j ∧ l'.isOpen = decide (n + 1 ≠ 3) := by
  obtain rfl := W.seat
  obtain rfl := W.rid'
  let ν : Sit → Bytes := fun _ => zeros 64
  let ct : Sit → Sit → Bytes := fun _ _ => []
  set F := bf t n with hF
  have plain : ∀ f ∈ F, (f ≠ .nonces ∧ ∀ a a', f ≠ .ciphertexts a a') ∧ isList f = false := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> simp [hF, bf, fastRounds, isList]
  set x := cutOf t F (B n) ν ct l.party with hx
  set common := commonOf t F (B n) ν
  have cut : l.cut common (privateOf t F (B n) ct l.party) = some x :=
    cut_eq W.task (W.fields u.le) (fun _ => by simp [ν, zeros]) fun a a' i m _ => ((plain _ m).1.2 _ _ rfl).elim
  let Post (y : Bytes) (w' : Wires Tri) (s' : σ) : Prop := ∃ l', w' = { w with links := w.links.set c l' } ∧ Q (L.core s') ∧
    BLink rid t M c₀ l.sid l.party e (n + 1) l' ∧ l'.last = B (n + 1) l.party ∧ l'.isOpen = decide (n + 1 ≠ 3)
  suffices Can L.toLow (act kit (.reply c common (privateOf t F (B n) ct l.party))) w s Post from
    let ⟨y, w', s', p, l', a, q⟩ := this; ⟨y, l', s', a ▸ p, q⟩
  let w₀ : Wires Tri := { w with links := w.links.set c { l with isOpen := false } }
  have test : Can L.toLow (Road.testing kit c x w common l) w₀ s Post := by
    unfold Road.testing
    refine can_calm0 (calm_spoiled l) fun bad s₂ c₂ _ eb => ?_
    subst eb
    rw [if_neg (by rw [W.n']; omega)]
    show Can L.toLow (viewing kit c x w common ∅ l l.sid) w₀ s₂ Post
    have r0 : l.common x w 0 common = heard t F (B n) ν l.sid none :=
      heard_eq (first := none) W.task rfl ⟨by simp only [W.n']; omega, fun m => (plain _ m).1.1 rfl⟩ k.k
    have tr : l.fast ∧ l.attempts ≠ 0 := ⟨W.short, by rw [W.tries]; decide⟩
    set m := factsAt t M c₀ n common (heard t F (B n) ν l.sid none).sum with hm
    suffices rest : ∀ s₃, L.core s₃ = L.core s → Can L.toLow (Road.sealing kit c x w common ∅ (some m) l l.sid) w₀ s₃ Post by
      unfold viewing Link.facts
      rw [if_pos tr, r0]
      by_cases n0 : n = 0
      · rw [if_pos (by rw [W.n', W.start, n0]), W.at', map_eq_pure_bind, LawfulMonad.bind_assoc]
        obtain ⟨y, a, e⟩ := pk (heard t F (B n) ν l.sid none) s₂ c₂
        refine can_down a ?_
        rw [pure_bind, e n0 rfl, W.masked, W.picks.1 n0]
        exact (show m = _ from if_pos n0) ▸ rest s₂ c₂
      · rw [if_neg (by rw [W.n', W.start]; omega), pure_bind]
        have : l.later (heard t F (B n) ν l.sid none).sum common = m := by
          rw [hm, factsAt, if_neg n0, Link.later]
          by_cases n1 : n = 1
          · rw [if_pos (by rw [W.n', W.start, n1]), if_pos n1, W.picks.2 n1, W.task]
          · rw [if_neg (by rw [W.n', W.start]; omega), if_neg n1, W.live (by omega)]; rfl
        rw [this]; exact rest s₂ c₂
    intro s₃ c₂
    unfold Road.sealing
    refine can_calm0 (calm_hash _ _) fun dg s₄' c₄' _ ed => ?_
    dsimp only
    rw [if_neg (by rw [W.n']; omega)]
    rw [viewed, mask_dgm] at ed
    set l₁ : Link Tri := { l with sid := l.sid, n := l.n + 1, digest := dg }
    show Can L.toLow (auditing l.task c x w common ∅ (some m) l.sid l₁) w₀ s₄' Post
    rw [auditing, if_neg (by simp only [l₁, W.n']; omega)]
    show Can L.toLow (stepping l.task c x w common ∅ (some m) l₁ 0) w₀ s₄' Post
    have r : l₁.common x w 0 common = heard t F (B n) ν l.sid none :=
      heard_eq (first := none) W.task rfl ⟨by simp only [l₁, W.n']; omega, fun m => (plain _ m).1.1 rfl⟩ k.k
    have no : ¬ ((primed x w common l₁ 0).n = 19 ∧ (primed x w common l₁ 0).attempts = 0 ∧ (primed x w common l₁ 0).task.attempts ≠ 0) := fun u => tr.2 u.2.1
    let l₀ : Link Tri := { primed x w common l₁ 0 with extra := 0 }
    suffices go : Can L.toLow (Road.stepped l.task c x ∅ (some m) l₀ (heard t F (B n) ν l.sid none)) w₀ s₄' Post by
      unfold stepping
      dsimp only
      rw [r, Link.owing, if_neg no, if_pos (show (primed x w common l₁ 0).fast ∧ (primed x w common l₁ 0).attempts ≠ 0 from tr)]
      have ow (y) : (primed x w common l₁ 0).owes y = 0 := owes_zero W.owed y
      split_ifs
      · rw [pure_bind, ow]; exact go
      · obtain ⟨y, a, -⟩ := pk (marked (some m) (heard t F (B n) ν l.sid none)) s₄' (c₄'.trans c₂)
        rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
        have a' : L.act (.peek ((primed x w common l₁ 0).runBelow.elim id id) (marked (some m) (heard t F (B n) ν l.sid none))) s₄' y s₄' := by
          rw [show (primed x w common l₁ 0).runBelow = .inr e from W.at']; exact a
        refine can_down a' ?_
        rw [pure_bind, ow]; exact go
    generalize s₄' = s₄ at c₄' ⊢
    have c₄ := c₄'
    obtain ⟨s₅, a, q, ln, rc, st, hst, gv⟩ := step l₀ s₄ ⟨fun _ => none, l₀.received x, ∅⟩ W.at' W.short rfl W.task ed (c₄.trans c₂)
    unfold Road.stepped
    simp only [Road.deposits_none (l := l₀) no]
    refine can_down (L.seen s₄) (can_down a (can_down (L.seen s₅) ?_))
    dsimp only
    rw [if_neg (by simp [pubs, rc, c₄, c₂]), after'_plain (W.task ▸ k.k)]
    have at₁ : (if (stepsOf (L.core s₄)).length < (stepsOf (L.core s₅)).length then Sum.inr (stepsOf (L.core s₄)).length
        else l₀.runBelow) = .inr e := (if_neg (by simp [stepsOf, ln, c₄, c₂])).trans W.at'
    have W' : BLink rid t M c₀ l.sid l.party e (n + 1)
        (plainAfter l.task l₀ (heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅))) := by
      refine ⟨rfl, W.task, W.tries, W.start, congrArg (· + 1) W.n', at₁, fun _ => ?_, W.short, rfl, ed,
        (if_neg no).trans W.masked, W.owed, nofun, fun n1 => ?_⟩
      · simp only [plainAfter, at₁, Sum.getRight?_inr, Option.bind_some, Option.mem_def.1 hst]
        split_ifs at gv with c3
        · obtain ⟨rfl, e⟩ := gv; exact e
        · cases st <;> first | exact W.live (by omega) | exact (gv _ rfl).elim
      · rw [if_pos n1] at gv
        simp only [plainAfter, at₁, Sum.getRight?_inr, Option.bind_some, Option.mem_def.1 hst, gv.1]; rfl
    generalize plainAfter l.task l₀ (heard t F (B n) ν l.sid none) (stepsOf (L.core s₄)) (stepsOf (L.core s₅)) = l₂ at W' ⊢
    refine can_put2 _ _ _ fun y b op' s₆ c₆ _ v => ?_
    obtain ⟨rfl, rfl, -⟩ := v _ rfl
    exact ⟨{ l₂ with last := B (n + 1) l.party, isOpen := !Last l₂ }, congrArg (fun x => { w with links := x }) (List.set_set ..), c₆ ▸ q,
      ⟨W'.1, W'.2, W'.3, W'.4, W'.5, W'.6, W'.7, W'.8, W'.9, W'.10, W'.11, W'.12, W'.13⟩, rfl, (congrArg (!·) (bf_last W' u)).trans (by simp)⟩
  refine can_get ?_
  rw [hl]
  dsimp only
  rw [reply_eq]
  refine can_get (can_need op (can_modify ?_))
  rw [cut]
  dsimp only [Option.elim]
  rcases ey : x.listed l.party with _ | y
  · exact test
  rw [hx, listed_eq] at ey
  obtain ⟨g, m, -⟩ := Option.map_eq_some_iff.1 ey
  have m' := (plain _ (List.mem_of_find?_eq_some m)).2
  have m := List.find?_some m
  exact absurd (of_decide_eq_true m).1 (by simpa [isList] using m')
end MoulinHelped.ByteMove.Run.Sign
