import Block.Joined.Proof.Path.Move
import Block.Active.Proof.Played.EngineLoop
import Block.Active.Proof.Wire.Names
/-! # A session of the relay is a path of the whole network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played
open MoulinBlock.Engine.Witness.Enter (Hops landed sentOf crew echoAt Ahead Keeps together_round obeys_crew common_congr held_congr
  Says tells_crew)
open MoulinBlock.Engine.Witness.Enter.At (landed_eq)
open Witness (echoOf view' bodies tagsFor bodies_cons)
variable {G : Setup} {F : Face G} {Γ : Suite G} {W : Way F Γ} {w₀ : Spot Γ} {ts : Set (Task G)} {t : Task G} {β γ : Type}
attribute [local irreducible] ZMod

theorem Mv.then {p : Player F Γ β} {f : β → Player F Γ γ} {a b x y log r log'} (h : Mv W p a x b)
    (h' : Walk (top W.g W.ok y) ((f x).serve (lines W.Φ W.ρ W.L W.s) b.whole) log r log') :
    Walk (top W.g W.ok y) ((p >>= f).serve (lines W.Φ W.ρ W.L W.s) a.whole) log r log' := by rw [serve_seq]; exact (h y log).bind h'
theorem crowd_length : (crowd t).length = #((t.old ∪ t.new) \ G.C) := by
  rw [← List.toFinset_card_of_nodup crowd_nodup]; exact congrArg _ (Finset.ext fun j => List.mem_toFinset.trans mem_crowd)
theorem card_on (hG : G.Ok) (ρ) : #(G.on ρ) ≤ 128 :=
  (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 _).1.injOn).trans (by simp)
variable {n h giv r z} {st : Spot Γ} (B : Board W w₀ ts t n h giv r z st)
include B
theorem Board.cases {c : ℕ} {b} (hb : st.h.runs[c]? = some b) :
    w₀.h.runs[c]? = some b ∨ b.dg = (t, z.cs) ∧ ∃ a, b = landed a (r b.party) ∧ a.given = giv b.party := by
  by_cases hc : c < w₀.len
  · exact .inl ((B.grown.low c hc).symm.trans hb)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
  have hl : i < (crowd t).length := Nat.lt_of_add_lt_add_left ((List.getElem?_eq_some_iff.1 hb).1.trans_eq B.grown.len)
  obtain ⟨⟨a, ha, e1, e2, e3⟩, -⟩ := B.seat i _ (List.getElem?_eq_getElem hl)
  obtain rfl := Option.some.inj (hb.symm.trans ha)
  rw [(landed_eq a _).1, (landed_eq a _).2, e1]
  exact .inr ⟨e2, a, rfl, e3⟩
theorem Board.calm {κ} (I : Calm w₀ ts κ) (hh : (honest t.old).head? = some h) :
    Calm { st with h := { st.h with passed := w₀.len :: st.h.passed } } (insert t ts) (κ + if t.to.isSome then 1 else 0) := by
  have len := B.grown.len
  have pos := (List.getElem?_eq_some_iff.1 (crowd_head hh)).1
  refine ⟨⟨rfl, fun _ _ => rfl, rfl, B.grown.book.trans len.symm, B.grown.named, fun c hc => B.grown.high c (len ▸ hc)⟩, fun b hb => ?_,
    fun c hc => ?_, ?_, B.flat.mono fun s _ q => q.elim .inr fun q => .inl q.1⟩
  · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
    rcases B.cases hc with e | ⟨e, -⟩
    exacts [.inr (I.tasks b (List.mem_of_getElem? e)), .inl (congrArg Prod.fst e)]
  · show c < st.len
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := I.passed c (B.grown.passed ▸ hc); omega
  have e1 : (st.h.runs.drop w₀.len).map (fun a => (a.party, a.dg.1)) = (crowd t).map (·, t) := List.ext_getElem? fun i => by
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_drop]
    rcases e : (crowd t)[i]? with _ | j
    · rw [List.getElem?_eq_none (len.le.trans (Nat.add_le_add_left (List.getElem?_eq_none_iff.1 e) _))]; rfl
    · obtain ⟨⟨a, ha, e1, e2, -⟩, -⟩ := B.seat i j e
      rw [ha, Option.map_some, (landed_eq a _).1, (landed_eq a _).2, e1, e2]; rfl
  rw [← I.count, earlier_eq, earlier_eq]
  show st.h.runs.countP _ = _
  rw [← List.take_append_drop w₀.len st.h.runs, List.countP_append, B.grown.take]
  refine congrArg _ ?_
  have e2 := congrArg (List.countP fun x : Party G × Task G => decide ((honest x.2.old).head? = some x.1 ∧ x.2.to.isSome)) e1
  rw [List.countP_map, List.countP_map] at e2
  refine ((List.countP_congr fun a _ => by rw [decide_eq_true_iff, comp_apply, decide_eq_true_iff]; rfl).trans e2).trans ?_
  split_ifs with k
  · refine (List.countP_congr (q := (· == h)) fun j _ => ?_).trans (List.count_eq_one_of_mem crowd_nodup (List.mem_of_getElem? (crowd_head hh)))
    rw [comp_apply, decide_eq_true_iff, beq_iff_eq, hh]
    exact ⟨fun e => (Option.some.inj e.1).symm, fun e => ⟨e ▸ rfl, k⟩⟩
  · exact List.countP_eq_zero.2 fun j _ e => k (of_decide_eq_true e).2
omit B
/-- `Plays`, where the network also holds the first honest party, the task and the nonces for the first run of the session. -/
def Seated : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G),
  ∃ Idle : Whole Γ → Set (Task G) → ℕ → Prop, Idle .init ∅ 0 ∧ ∀ g ok w ts κ (t : Task G) n P, let o := w.2.2.1.runs.length
    G.Ok → t.Ok → Idle w ts κ → t ∉ ts → (t.to.isSome → κ < G.R ∧ κ < L.tries) → o + #((t.old ∪ t.new) \ G.C) ≤ ρ.nb →
    w.2.1.matrices L s.W t = some s.W → (ρ.lay t).Fits t → Engine.Witness.Plain t (ρ.lay t) n →
    (∀ i ∈ (t.old ∪ t.new) \ G.C, ∀ j ∈ (t.old ∪ t.new) \ G.C, i < j → ok (keyOf (t, nonces t o) i j, i, j)) → Ends (scene ρ s t) P →
    ∃ a out e w' d told, (∀ h ∈ (honest t.old).head?, w'.1.runs[o]? = some (h, t) ∧ w'.2.1.nonces o = some (nonces t o)) ∧
      (t.to = none → told = some out.told) ∧ P a out ∧ (∀ j ∈ t.old, (a j).out = some out) ∧ Holds (scene ρ s t) a out e ∧
      Idle w' (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w'.2.2.1.runs.length = o + #((t.old ∪ t.new) \ G.C) ∧
      (∀ c ∈ t.to, w'.2.1.seeded (c, κ + 1) = some 0) ∧ ∀ (v : Piece → F.W) y log, Walk (top g ok y)
        ((session Φ t o s ρ (n + 7) v).serve (lines Φ ρ L s) w) log
        ((some y, fun j => if j ∈ (t.old ∪ t.new) ∩ G.C then some (trimmed t j (a j)) else none, d, told), w') ((v d, e) :: log)
theorem seated : Seated := fun G F Γ Φ ρ L s => by
  refine ⟨fun w ts κ => ∃ x : Spot Γ, w = x.whole ∧ Calm x ts κ, ⟨⟨.init, _, _, .init _, fun _ _ => none⟩, rfl,
    ⟨rfl, nofun, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, nofun, nofun, rfl, ⟨nofun, nofun, fun _ => rfl, nofun⟩, fun _ _ => .inl fun _ => rfl, nofun⟩, ?_⟩
  rintro g ok _ ts κ t n P o hG ht ⟨w₀, rfl, I⟩ new hR hn hm hF hP hok hE
  let W : Way F Γ := ⟨Φ, ρ, L, s, g, ok⟩
  replace hok : Keys W t w₀.len := hok
  obtain ⟨h, hh⟩ : ∃ h, (honest t.old).head? = some h := by
    obtain ⟨j, hj⟩ := honest_old hG ht
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem (mem_honest.2 (mem_sdiff.2 hj))))
  have ho := head_old hh
  have up {j} (hj : j ∈ t.old) : j ∈ t.old ∪ t.new := mem_union_left _ hj
  have hh' := mem_crowd.1 (List.mem_of_getElem? (crowd_head hh))
  have hS : #(t.old ∪ t.new) ≤ 256 := (card_union_le ..).trans (add_le_add (Engine.Witness.Sum.card_old (D := scene ρ s t) hG ht).2
    (show #(t.to.elim ∅ G.on) ≤ 128 by cases t.to; exacts [Nat.zero_le _, card_on hG _]))
  let b₀ (b : Body G) : Common G := ⟨b, nonces t w₀.len, fun j => if j ∈ t.old ∪ t.new then List.replicate 8 0 else [], 0⟩
  let v (j : Party G) (b : Body G) := cells (share W (t, [b₀ b]) j)
  obtain ⟨a, out, hk, hout, pa⟩ := hE v fun b => cells_sum (share_sum (d := (t, [b₀ b])))
  set κ' := fun j => if j ∈ (scene ρ s t).t.old ∪ (scene ρ s t).t.new then some (a j) else none with eκ
  have ha (j) (hj : j ∈ t.old ∪ t.new) : κ' j = some (a j) := if_pos hj
  have hs : ∀ j ∈ t.old ∪ t.new, (κ' j).isSome := fun j hj => by rw [ha j hj]; rfl
  obtain ⟨r₀, h1, h2⟩ := together_round ⟨h, up ho⟩ hk hs
  replace h1 (j) (hj : j ∈ t.old ∪ t.new) : Hops (if j ∈ t.old then Engine.Witness.naming (v j) (crew (scene ρ s t) j) else crew (scene ρ s t) j) (r₀ j) := by
    have := h1 j hj
    by_cases o : j ∈ (scene ρ s t).t.old
    exacts [by rwa [crew, if_pos o, if_pos (show j ∈ t.old from o)] at *, by rwa [crew, if_neg o, if_neg (show j ∉ t.old from o)] at *]
  have ob (j) (hj : j ∈ t.old ∪ t.new) := obeys_crew (D := scene ρ s t) hF hP hj
  obtain ⟨hS', n', hn'⟩ := h2.resolve_left fun c => by
    have := h1 h (up ho)
    rw [c h (up ho), ha h (up ho), if_pos ho] at this
    simpa [List.range'] using ((ob h (up ho)).hops (hops_named this) _ rfl).1
  let H (j : Party G) (x : Got G) := if j ∈ t.old then v j x.body else x.held
  have : ∀ j, ∃ r : Stop G, sentOf r = sentOf (r₀ j) ∧ (j ∈ t.old ∪ t.new → ∃ m q, r = .inr (m, q) ∧
      r₀ j = .inr (m, fun x => q { x with held := H j x }) ∧ Hops (crew (scene ρ s t) j) (.inr (m, q))) := fun j => by
    by_cases hj : j ∈ t.old ∪ t.new
    swap; · exact ⟨_, rfl, fun c => absurd c hj⟩
    have p := h1 j hj
    by_cases o : j ∈ t.old
    · obtain ⟨m, q, e, p⟩ := hops_naming (by rwa [if_pos o] at p) (hS' j hj)
      exact ⟨.inr (m, q), by rw [e]; rfl, fun _ => ⟨m, q, rfl, by simp only [H, if_pos o, e], p⟩⟩
    · obtain ⟨⟨m, q⟩, e⟩ := Sum.isRight_iff.1 (hS' j hj)
      exact ⟨_, rfl, fun _ => ⟨m, q, e, by simp only [H, if_neg o, e], by rwa [if_neg o, e] at p⟩⟩
  choose r e₀ hr using this
  obtain ⟨r₁, g1, g2⟩ := together_round ⟨h, up ho⟩ hn' hs
  let R := Engine.Witness.relay t (ρ.lay t) 0 fun i => sentOf (r i)
  have h3 (j) (hj : j ∈ t.old ∪ t.new) : ∃ m q, r j = .inr (m, q) ∧ Hops (crew (scene ρ s t) j) (.inr (m, q)) ∧ m.echo = echoAt t n j 0 ∧
      Engine.Witness.Enter.Deaf (j ∈ t.old) m.echo q ∧ Hops (q { R j with held := H j (R j) }) (r₁ j) ∧
      Engine.Witness.Enter.Stop.Obeys (j ∈ t.old) (r₁ j) ((List.range' 1 (n + 5 + 1)).map (echoAt t n j)) fun rs =>
        Keeps ({ R j with held := H j (R j) } :: rs) := by
    obtain ⟨m, q, e, e', p⟩ := hr j hj
    obtain ⟨es, e1, hd, o⟩ := (ob j hj).hops p
    obtain ⟨e2, rfl⟩ := List.cons.inj e1
    have := g1 j hj
    rw [e', show (fun i => (r₀ i).elim (fun _ => {}) (·.1)) = fun i => sentOf (r i) from funext fun i => (e₀ i).symm] at this
    exact ⟨m, q, e, p, e2.symm, hd, this, (o _).hops this⟩
  obtain ⟨x, st₁, y, st₂, own, st₃, p1, p2, p3, B⟩ := play_open (W := W) (n := n) (r := r) I ht hh hR (crowd_length (t := t) ▸ hn) hm fun j hj => by
    obtain ⟨m, q, e, p, hm, -⟩ := h3 j hj
    rw [e]; exact ⟨p, nofun, hm.trans (by simp [echoAt])⟩
  have body {giv r z st} (B : Board W w₀ ts t n h giv r z st) : ∀ i ∈ t.old ∪ t.new, (sentOf (r i)).body = bodies z.y i := fun i hi => by
    rw [bodies, (B.said i hi).1]; exact (expected_body ..).1.symm
  obtain ⟨z₁, st₄, p4, ez, -, B₁⟩ := play_round (Ly := ρ.lay t) (r' := r₁) (H := fun j => H j (R j)) new hS hh hok B (fun j _ => by
      simp only [H, true_and]
      refine ite_congr rfl (fun _ => congrArg (fun b => cells (share W (t, [b]) j)) ?_) fun _ => congrFun (held_congr (body B)) j
      rw [reply, funext (B.first rfl)]
      exact congrArg b₀ (common_congr (body B))) (fun j hj => by
      obtain ⟨m, q, e, -, hm, hd, p, o⟩ := h3 j hj
      exact ⟨m, q, e, hm, hd, by rwa [← hd.1 (by rw [hm]; simp [echoAt])] at p, Ahead.ne (t := t) (L := ρ.lay t) (g := 0) g2 hs hj⟩) 0
  have l₁ : z₁.cs.length = 1 := by rw [ez]; rfl
  obtain ⟨r₂, g3, h4⟩ := next_stops (Ly := ρ.lay t) (Post := fun j rs => Keeps ({ R j with held := H j (R j) } :: rs)) (up ho) hs g2 fun j hj => by
    obtain ⟨_, _, -, -, -, -, -, o⟩ := h3 j hj
    exact o
  let R₁ := Engine.Witness.relay t (ρ.lay t) 0 fun i => sentOf (r₁ i)
  obtain ⟨z₂, st₅, p5, ez₂, es₂, B₂⟩ := play_round (Ly := ρ.lay t) (r' := fun j => turned (trimmed t j) (r₂ j)) (H := fun j => (R₁ j).held) new hS hh hok B₁
    (fun j _ => by rw [if_neg fun c => by rw [c.1] at l₁; cases l₁]; exact congrFun (held_congr (body B₁)) j) (fun j hj => by
      obtain ⟨m, q, e, hm, hd, p, -⟩ := h4 j hj
      refine ⟨m, q, e, l₁ ▸ hm, hd, ?_, turned_ne (Ahead.ne g3 hs hj)⟩
      have p := hops_map (trimmed t j) p
      by_cases o : j ∈ t.new
      · rw [show trimmed t j = id from funext fun _ => if_pos o] at p ⊢
        rw [Option.map_id_fun, id_map] at p
        rwa [got, if_pos o]
      · obtain ⟨m₀, q₀, -, p₀, -, -, p₁, -⟩ := h3 j hj
        rw [got, if_neg o, ungiven (D := scene ρ s t) ((mem_union.1 hj).resolve_right o) o m₀ q₀ p₀ _ m q (e ▸ p₁) (R₁ j)]
        rwa [show trimmed t j = fun a => { a with given := 0 } from funext fun _ => if_neg o] at p ⊢) 1
  have l₂ : z₂.cs.length = 2 := by rw [ez₂, List.length_cons, l₁]
  rw [l₁] at B₂
  rw [if_pos l₁] at es₂
  obtain ⟨z, st, r', p6, B', l₃, ⟨es, l, eb, lg, heard⟩, q⟩ := play_loop (W := W) (Ly := ρ.lay t) (n := n) (Post := fun j a => a.given = (R₁ j).given)
    (I := fun bs k => h ∈ t.old → Says (ρ.lay t) bs k) new hS hh hok hs
    (((List.range (n + 5)).map Nat.succ).map Nat.succ) r₂ z₂ st₅ [{ R h with held := H h (R h) }, R₁ h] l₂.ge B₂ g3 (fun j hj => by
      obtain ⟨_, _, -, -, -, -, o⟩ := h4 j hj
      rw [l₂, List.length_map, List.length_map, List.length_range]
      convert o using 2
      exact funext fun a => propext ⟨fun e => ⟨_, _, _, rfl, e⟩, fun ⟨_, _, _, e, e'⟩ => by cases e; exact e'⟩) (by
      rw [ez₂, bodies_cons, ez, bodies_cons, show (reply w₀ t (ρ.lay t) z₁).body = _ from (common_congr (body B₁)).symm,
        show (reply w₀ t (ρ.lay t) _).body = _ from (common_congr (body B)).symm]; rfl) (by
      obtain ⟨m₀, q₀, -, p₀, -, -, p₁, -⟩ := h3 h (up ho)
      obtain ⟨m, q, e, -, -, p, -⟩ := h4 h (up ho)
      exact heeds_next (bs := [_]) (e ▸ heeds_next (bs := []) ((tells_crew (D := scene ρ s t) hF h).hops p₀) p₁) p)
  have told : Engine.Witness.toldBy (ρ.lay t) z.signs z.cs = some out.told := by
    obtain ⟨x₁, x₂, x₃, l', e, sy⟩ := heard _ (ha h (up ho)) ho
    obtain ⟨-, e⟩ := List.cons.inj e
    obtain ⟨e₂, e⟩ := List.cons.inj e
    obtain rfl : l = x₃ :: l' := e
    have g0 := lg x₃ (.head _)
    have := sy out (hout h ho)
    rw [g0, ← e₂, ← es₂, ← es] at this
    simp only [Engine.Witness.toldBy, ← eb, List.cons_append, List.nil_append, List.map_cons, this]
    rfl
  have fin (j) (hj : j ∈ t.old ∪ t.new) : r' j = .inl (some (trimmed t j (a j))) := by rw [(q j hj).1, ha j hj]; rfl
  have same (j) : (trimmed t j (a j)).σ = (a j).σ ∧ (trimmed t j (a j)).lo = (a j).lo ∧ (trimmed t j (a j)).out = (a j).out := by
    unfold trimmed; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have run : ∀ j ∈ (t.old ∪ t.new) \ G.C, ∀ p : Run G → Bool, (∀ b, p b → b.party = j ∧ b.dg.1 = t) → (∀ b, b.party = j → b.dg = (t, z.cs) → p b) →
      ∃ b, st.h.runs.find? p = some b ∧ b.kept = some (trimmed t j (a j)) ∧ (j ∈ t.new → b.given = (a j).given) := by
    intro j hj p hp' hp
    have hj' := (mem_sdiff.1 hj).1
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 (mem_crowd.2 hj)
    obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat c j hc
    obtain ⟨b', hb'⟩ : ∃ b', st.h.runs.find? p = some b' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨_, List.mem_of_getElem? hb, hp _ ((landed_eq ..).1.trans e1) ((landed_eq ..).2.trans e2)⟩
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    obtain ⟨e5, e8⟩ := hp' _ (List.find?_some hb')
    obtain e | ⟨-, b₂, e3, e4⟩ := B'.cases hc'
    · exact absurd (e8 ▸ I.tasks _ (List.mem_of_getElem? e)) new
    rw [e5, fin j hj'] at e3
    refine ⟨_, hb', by rw [e3]; rfl, fun o => ?_⟩
    rw [e3, (q j hj').2 _ (ha j hj')]
    exact e4.trans (by rw [e5]; exact (if_pos rfl).trans (if_pos o))
  let w' : World G := ⟨st.h.runs, [], [], []⟩
  let kp (j : Party G) := (w'.run (t, z.cs) j).bind (·.kept)
  have kept (j) (hj : j ∈ t.old \ G.C) : kp j = some (trimmed t j (a j)) := by
    obtain ⟨b, hb, e, -⟩ := run j (mem_sdiff.2 ⟨up (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) (fun b => b.party = j ∧ b.dg = (t, z.cs))
      (fun _ h => ⟨(of_decide_eq_true h).1, congrArg Prod.fst (of_decide_eq_true h).2⟩) fun b e e' => decide_eq_true ⟨e, e'⟩
    simp only [kp, World.run, w', hb, Option.bind_some, e]
  obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat 0 h (crowd_head hh)
  rw [fin h (up ho)] at hb
  let e : Outputs G := ⟨t, out.told, fun j => out.held.map ((scene ρ s t).share j ((kp j).elim 0 (·.σ))), w'.holds (t, z.cs),
    fun j => (kp j).elim 0 (·.lo.2.2)⟩
  refine ⟨a, out, e, Spot.whole { st with h := { st.h with passed := w₀.len :: st.h.passed } }, chain (Γ.hash ∘ .inl) (t, nonces t w₀.len) (Digest.near (t, z.cs)).2,
    Engine.Witness.toldBy (ρ.lay t) z.signs z.cs, fun h' e' => by
      cases hh.symm.trans e'; exact ⟨(B'.seat 0 h (crowd_head hh)).2.2.2.2.1, (B'.seat 0 h (crowd_head hh)).2.1⟩, fun _ => told, pa, hout, ⟨rfl, rfl, fun j hj => by simp only [e, kept j hj, Option.elim_some, same j]; exact ⟨trivial, trivial⟩, fun j hj => ?_⟩, ⟨_, rfl, B'.calm I hh⟩,
    crowd_length (t := t) ▸ B'.grown.len, fun c hc => I.count ▸ B'.seed ⟨n + 3, by rw [l₃, l₂]; simp; omega, by simp [echoAt, ho]⟩ c hc, fun u y log => ?_⟩
  · obtain ⟨hj, hc⟩ := mem_sdiff.1 hj
    obtain ⟨b, hb, -, e⟩ := run j (mem_sdiff.2 ⟨mem_union_right _ hj, hc⟩) (fun b => b.party = j ∧ b.dg.rid.near = (Digest.rid (t, z.cs)).near)
      (fun _ h => ⟨(of_decide_eq_true h).1, (Engine.Witness.Enter.At.near_task (Digest.rid _)).symm.trans
        ((congrArg Prod.fst (of_decide_eq_true h).2).trans (Engine.Witness.Enter.At.near_task _))⟩) fun b e e' => decide_eq_true ⟨e, by rw [e']⟩
    show w'.holds (t, z.cs) j = _
    rw [World.holds, if_pos (show j ∈ t.new from hj), hb, ← e hj]
    rfl
  have dg : (landed b (.inl (some (trimmed t h (a h))))).dg = (t, z.cs) := e2
  have pt : (landed b (.inl (some (trimmed t h (a h))))).party = h := e1
  have p7 := play_pass (W := W) (D := st.D) (u := st.u) (tags := tagsFor t z.y h) (e := e) (by rw [dg]; exact hS) hb
    (by rw [dg]; exact fine hok (B'.name fun c => by rw [c, l₂] at l₃; simp at l₃)) (by rw [dg, pt]; exact hh') (by rw [Run.Leads, dg, pt]; exact hh) rfl
    (fun c => (I.passed _ (B'.grown.passed ▸ c)).false)
    (by simp only [World.entry, dg, landed, e2, Option.bind_eq_bind, Option.bind_some, (same h).2.2, hout h ho]; rfl) (fun j hj => by
      rw [dg, pt] at hj; rw [dg, pt]
      have f : outEcho t j (r' j) = some .final := by rw [fin j (mem_of_mem_erase hj)]; rfl
      rw [(B'.tags (up ho) hj f).1, (B'.said j (mem_of_mem_erase hj)).2 f]) (u (chain (Γ.hash ∘ .inl) (t, nonces t w₀.len) (Digest.near (t, z.cs)).2)) y log
  refine p1.then (p2.then (p3.then (Mv.then (x := z) (b := st) (by
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.foldlM_cons]
    exact p4.bind (by rw [List.foldlM_cons]; exact p5.bind p6)) ?_)))
  dsimp only
  rw [hh, show (fun j => if j ∈ (t.old ∪ t.new) ∩ G.C then some (trimmed t j (a j)) else none) = fun j => (z.own j).getLeft?.join from funext fun j => by
    rw [B'.own j]; split_ifs with c
    exacts [by rw [fin j (mem_inter.1 c).1]; rfl, rfl], serve_seq]
  refine Walk.bind (a := (some y, Spot.whole { st with h := { st.h with passed := w₀.len :: st.h.passed } })) ?_ (.ret _ _)
  refine Walk.bind (p := lines Φ ρ L s (.inl (.pass _ _ _)) st.whole) (Walk.map (fun r : (Option F.T × Book Γ) × Desk G × Held Γ => (r.1.1, r.1.2, r.2))
    (a := ((some y, st.b), Spot.below { st with h := { st.h with passed := w₀.len :: st.h.passed } })) ?_) (.ret _ _)
  exact Walk.bind (p := carried ρ L s (.inl (.inl (.pass _ _ _))) st.below)
    (p7.map fun r : (Option F.T × Desk G) × Held Γ => (r.1.1, r.1.2, r.2)) (.ret _ _)
theorem plays : Plays := fun G F Γ Φ ρ L s => (seated G F Γ Φ ρ L s).imp fun _ h => ⟨h.1, fun g ok w ts κ t n P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ =>
  let ⟨a, out, e, w', d, told, _, rest⟩ := h.2 g ok w ts κ t n P a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁; ⟨a, out, e, w', d, told, rest⟩⟩
end MoulinBlock.EngineWire.Played
