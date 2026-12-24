import MoulinHelped.Witness.FastSigningOnBytes.Phase
open Shared.Gauss Moulin.Engine MoulinMajority MoulinHelped.ByteBlame MoulinHelped.MacField
/-! # The bytes of each message of a four-round phase -/
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.ByteMove.Run.Walk
open MoulinHelped.Approvals (hashOf pubs)
open MoulinHelped.ByteBlame.Road (reply_eq viewing auditing stepping primed after' isList)
open MoulinHelped.ByteMove.Run.Ideal (table code label_ne)
section
variable {σ : Type} {o : Oracles} {h : Bytes → Common.Dig} {L : Low σ o h} {w : Wires Tri} {s : σ}
def Summed (l : Link Tri) (b : Message Tri) (y : Bytes) : Prop :=
  ∀ a f, l.fields = [.sum a f] → l.party ∈ a → l.task.receivers = ∅ → y = pack f b.sum
theorem calm_summed (l : Link Tri) (b : Message Tri) : Calm L 0 (l.message b) fun y _ => Summed l b y := by
  by_cases c : ∃ a f, l.fields = [.sum a f] ∧ l.party ∈ a
  · obtain ⟨a, f, e, u⟩ := c
    unfold Link.message
    rw [e, List.filter_cons_of_pos (by exact decide_eq_true u), List.filter_nil]
    exact calm_pure fun _ _ _ e' _ r => by rw [e] at e'; cases e'; simp [r]
  exact (calm_message l b).mono fun _ _ _ _ _ e u => (c ⟨_, _, e, u⟩).elim
theorem can_summed {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (∀ b', x = .sent b' → b = b' ∧ op = !Last l ∧ Summed l b y) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L (l.put c x) w s P := by
  cases x with
  | sent b => exact can_modify ((calm_summed l b).can fun y s₁ a k v => go y b _ s₁ a k fun _ e => by
      cases e; refine ⟨rfl, congrArg (!·) (congrArg l.fields.any (funext fun f => ?_)), v⟩; cases f <;> rfl)
  | _ => exact can_modify (can_pure (go _ l.last false s rfl keeps_refl fun _ e => by cases e))
end
variable {σ : Type} {o : Oracles} {rid : Common.Dig} {L : Low2 σ o (Ideal.table rid)} {w : Wires Tri} {s : σ} {t : Task Tri}
  {ρ : Bytes} {M : Vals} {c₀ : ℕ → Option Chal}
def sumForm (t : Task Tri) : ℕ → Form
  | 0 => [(true, 1536 * 1)] | 1 => [(false, 1), (true, 8 * 1)] | 2 => [(false, 4 * 1), (true, 8 * #t.signers * 1)] | _ => [(false, 1280 * 1)]
theorem bf_form {n : ℕ} (u : n ≤ 3) : bf t n = [.sum (t.signers.sort (· ≤ ·)) (sumForm t n)] := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
theorem sum_long (n : ℕ) (v : Vals) : 1 < (pack (sumForm t n) v).length := by
  rw [(Byte.pack_length _ _ :)]
  rcases n with _ | _ | _ | n <;> simp [sumForm, Form.size, width] <;> omega
theorem opens_bytes (k : Script.Kind t) (ks : t.signers = univ) {c l e m b z j} (hl : w.links[c]? = some l) (ha : l.runBelow = .inr e) (hr : l.sid.length = 64)
    (hm : m.length < 2 ^ 100) (seat : l.party = j) (task : l.task = t) (n19 : l.n = 19) (t0 : l.attempts = 0) (mk : l.masked = M) (ow : l.owed = 0)
    (d : ∀ (l' : Link Tri) s₁, l'.task = t → l'.digest = dgm rid 203 → L.core s₁ = L.core s → ∃ s₂, L.act (.fastSign l' e [0] m) s₁ (.sent b) s₂ ∧ L.core s₂ = z) :
    ∃ l' s', L.Makes (.sign c (encode [l.sid, counted [0], m, [1]])) (w, s) (some (pack (sumForm t 0) b.sum)) ({ w with links := w.links ++ [l'] }, s') ∧
      L.core s' = z ∧ BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen := by
  suffices Can L.toLow (act kit (.sign c (encode [l.sid, counted [0], m, [1]]))) w s fun y w' s' => ∃ l', w' = { w with links := w.links ++ [l'] } ∧
      L.core s' = z ∧ BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l' ∧ l'.last = b ∧ l'.isOpen ∧ y = pack (sumForm t 0) b.sum from
    let ⟨_, _, s', p, l', a, c₁, c₂, c₃, c₄, c₅⟩ := this; ⟨l', s', c₅ ▸ a ▸ p, c₁, c₂, c₃, c₄⟩
  refine can_get ?_
  rw [hl]; dsimp only
  rw [small' _ _ hr hm, ha]; dsimp only
  refine can_need ⟨rfl, by decide, Or.inl rfl, t0, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩ (can_down (L.seen s) ?_)
  refine can_calm0 (calm_hash _ _) fun dg s₂ c₂ _ e' => ?_
  let l₁ : Link Tri := { l with runBelow := .inr (stepsOf (L.core s)).length, digest := dg, start := l.n, attempts := (counted [0]).tail.length, live := 0, picks := if (1 : Fin 256) = 1 then (counted [0]).tail else [], fast := decide ((1 : Fin 256) = 1) }
  have W : BLink rid t M c₀ l.sid j (L.core s).2.runs.length 0 l₁ := ⟨seat, task, rfl, n19, n19, by simp [l₁, stepsOf], nofun, rfl, rfl, e'.trans (sign_dgm _), mk, ow, fun _ => rfl, nofun⟩
  obtain ⟨s₁, a₁, c₁⟩ := d l₁ s₂ task W.dg c₂
  rw [if_pos rfl]
  refine can_down a₁ (can_set (can_summed _ _ _ fun y b' op s₃ c₃ _ v => ?_))
  obtain ⟨rfl, rfl, rd⟩ := v b rfl
  exact ⟨{ l₁ with last := b', isOpen := !Last l₁ }, congrArg (fun x => { w with links := x }) (set_last ..), c₃.trans c₁,
    ⟨W.1, W.2, W.3, W.4, W.5, W.6, W.7, W.8, W.9, W.10, W.11, W.12, W.13⟩, rfl, (congrArg (!·) (bf_last W (by omega))).trans rfl,
    rd _ _ ((W.fields (by omega)).trans (bf_form (by omega))) (by simp [ks]) (W.task ▸ k.new)⟩
theorem brief_bytes (k : Script.Kind t) (ks : t.signers = univ) {B : ℕ → Sit → Message Tri} {c j e n l} {Q : GameState Tri → Prop} (u : n < 3) (hl : w.links[c]? = some l)
    (W : BLink rid t M c₀ ρ j e n l) (op : l.isOpen) (last : l.last = B n j)
    (pk : ∀ r s₁, L.core s₁ = L.core s → ∃ y, L.act (.peek e r) s₁ y s₁ ∧ (n = 0 → r = heard t (bf t n) (B n) (fun _ => zeros 64) ρ none → y = .testValue c₀))
    (step : ∀ (l' : Link Tri) s₁ p, l'.runBelow = .inr e → l'.fast = true → l'.extra = 0 → l'.task = t → l'.digest = dgm rid 203 → L.core s₁ = L.core s → ∃ s₂,
      L.act (.step l' (sealedOf t M c₀ ρ B n) p) s₁ (.sent (B (n + 1) j)) s₂ ∧ Q (L.core s₂) ∧
      (L.core s₂).2.runs.length = (L.core s).2.runs.length ∧ (L.core s₂).2.stored = (L.core s).2.stored ∧ ∃ x ∈ (stepsOf (L.core s₂))[e]?,
        if n + 1 = 1 then x = .testValue c₀ ∧ (List.range 32).countP (c₀ · ≠ none) = 1 else ∀ y, x ≠ .testValue y) :
    ∃ y l' s', L.Makes (bmove t B c n j) (w, s) (some y) ({ w with links := w.links.set c l' }, s') ∧ Q (L.core s') ∧ BLink rid t M c₀ ρ j e (n + 1) l' ∧
      l'.last = B (n + 1) j ∧ l'.isOpen = decide (n + 1 ≠ 3) ∧ y = pack (sumForm t (n + 1)) (B (n + 1) j).sum := by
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
    BLink rid t M c₀ l.sid l.party e (n + 1) l' ∧ l'.last = B (n + 1) l.party ∧ l'.isOpen = decide (n + 1 ≠ 3) ∧
    y = pack (sumForm t (n + 1)) (B (n + 1) l.party).sum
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
    refine can_summed _ _ _ fun y b op' s₆ c₆ _ v => ?_
    obtain ⟨rfl, rfl, rd⟩ := v _ rfl
    exact ⟨{ l₂ with last := B (n + 1) l.party, isOpen := !Last l₂ }, congrArg (fun x => { w with links := x }) (List.set_set ..), c₆ ▸ q,
      ⟨W'.1, W'.2, W'.3, W'.4, W'.5, W'.6, W'.7, W'.8, W'.9, W'.10, W'.11, W'.12, W'.13⟩, rfl, (congrArg (!·) (bf_last W' u)).trans (by simp),
      rd _ _ ((W'.fields u).trans (bf_form u)) (by simp [ks]) (W'.task ▸ k.new)⟩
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
