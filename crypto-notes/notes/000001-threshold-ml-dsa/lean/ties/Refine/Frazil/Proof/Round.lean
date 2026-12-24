import Refine.Frazil.Proof.Round.Step
/-! # An honest round -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

section
variable {g : key.Group} {b b' : Board} {S μ} {f f' : Live} {answers keys : List Bytes} {pass : Option Pass}
  (task : b.task = some (S, μ)) (run : b.run = some f) (sizes : Sizes answers g.profile.t.val (f.answerBytes g.profile)) (shown : f.shown ≠ [])
  (plain : ¬ f.Cuts ∧ ¬ Guarded g.profile)
  (ek : keeperKeys answers (32 * f.keys g.profile) (f.keepers g.profile) = some keys)
  (opens : Board.opensAll g S μ answers (f.bodies g.profile) (f.bodiesFrom g.profile)
    { f with chains := (f.chains ++ (List.range (f.keys g.profile)).map fun l =>
        chainStart f.first (rising S)[l]! (xorAt answers (32 * l) 32)).mapIdx fun j ch => keys[j]?.elim ch (chainKept ch) }
    { b with run := none, counts := { b.counts with bodies := b.counts.bodies + f.bodies g.profile, masked := b.counts.masked + f.masks g.profile } } =
    some (.ok (pass, f'), b'))
include task run sizes shown plain ek opens
theorem round_none {reply} (e : pass = none) (sums : maskedSums answers (f.masksFrom g.profile) (f.masks g.profile) = some reply) :
    b.round g answers = b'.steps g S μ f' reply := by
  cases b; cases task; cases run; subst e
  simp only [Board.round, plain.1, plain.2, Board.started, Board.reads, sizes, not_true_eq_false, if_false, shown, ek, opens, Option.map_some, sums, orElse, Except.map, Option.bind_some]
theorem round_some {ks sig} (e : pass = some (ks, sig)) : b.round g answers = some (match (generalizing := false) sig with
    | some sig => (.ok (.signed sig), { b'.show g f' ks with task := none })
    | none => (b'.show g f' ks).resume g) := by
  cases b; cases task; cases run; subst e
  cases sig <;> simp only [Board.round, plain.1, plain.2, Board.started, Board.reads, sizes, not_true_eq_false, if_false, shown, ek, opens, Option.map_some, Option.bind_some]
end

namespace Scene
variable {x : Scene} {f : Live} {b : Board} {reply : Bytes} {o : ℕ → Opened} {m : ℕ → Store}
theorem Mid.chain {d ps i} (h : x.Mid d ps i o) {o' : ℕ → Opened} (e : ∀ j ∈ members x.S, o' j = { o j with chain := (o' j).chain }) : x.Mid d ps i o' :=
  ⟨⟨h.team.row, h.team.keys, h.team.signers, fun j hj => by rw [e j hj]; exact h.team.own j hj, fun j hj => by rw [e j hj]; exact h.team.plain j hj, h.team.alone⟩,
    fun j hj => by rw [e j hj]; exact h.lists j hj,
    fun k y hy => (h.numbers k y hy).congr (fun j hj => by beta_reduce; rw [e j hj]) rfl⟩
theorem front_state {o m j a} (e : x.front f o m j = some (.ok a)) : a.1 = { x.picked f o m j with chain := a.1.chain } := by
  unfold front at e
  split at e
  · split at e
    · exact (keepers_state e).1
    · rw [pure_ok.1 e]
  · rw [pure_ok.1 e]
theorem front_ok {o m j e} : x.front f o m j ≠ some (.error e) := by
  intro c
  unfold front at c
  split at c
  · split at c
    · simp only [Opened.keepers, Lists.bind_some, drawn_some, pure_some] at c
      rcases c with ⟨_, ⟨_, -, c⟩, -⟩ | ⟨_, -, c⟩ <;> cases c
    · cases pure_some.1 c
  · cases pure_some.1 c

variable (h : x.Awaits b f reply o m)
include h
theorem Awaits.due_length : (x.due f).length = f.bodies x.p := span_length (by have := h.sizes; omega)
theorem Awaits.head_length {j : ℕ} (hj : j ∈ members x.S) : (x.head f (o j) (m j) j).length = 32 * f.keys x.p := by
  unfold head Live.keys; split
  · rw [Lists.kp_coinKeys_length, (h.own hj).1]
  · rfl
/-- The chains after the keys of the coin. -/
theorem Awaits.started (rest : ℕ → Bytes) (pos : 0 < f.bodies x.p) : f.chains ++ (List.range (f.keys x.p)).map (fun l => chainStart f.first (rising x.S)[l]!
    (xorAt ((rising x.S).map fun j => x.head f (o j) (m j) j ++ rest j) (32 * l) 32)) = (rising x.S).map (o · |>.chain) := by
  rw [h.chains, Live.keys]
  by_cases c : f.opened = 0
  · rw [if_pos c, if_pos ⟨c, pos⟩, List.nil_append]
    have t := h.mid.team
    refine List.ext_getElem (by simp [t.signers.1]) fun l h1 h2 => ?_
    rw [List.length_map] at h2
    have hl := mem_iff.1 (List.getElem_mem h2)
    have := ((coins_holds x.aes x.g x.all x.S x.s x.μ x.coin x.rid x.positions x.digests).2 _ _ x.shown t
      (fun j hj => ⟨(h.lists j hj).2.2.2.1, rfl⟩) l _ (List.getElem?_eq_getElem h2)).2 rfl
    rw [List.getElem_map, List.getElem_map, List.getElem_range, getElem!_pos _ l h2, (h.lists _ hl).2.2.2.2.2.2.2.2 c, h.view.2.2.1]
    refine Eq.trans (congrArg _ ?_) this
    simp only [xorAt, Desk.cutAt, List.map_map]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have len : (Opened.coinKeys (x.s j) (x.picked f (o j) (m j) j)).length = 32 * (rising x.S).length := by
      rw [Lists.kp_coinKeys_length, (h.own (mem_iff.1 hj)).1, t.signers.1]
    simp only [Function.comp_apply, head, if_pos (And.intro c pos)]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rw [if_neg c, if_neg fun a => c a.1]; simp
/-- The keys of the keepers, and the chains after them. -/
theorem Awaits.kept {a : ℕ → Opened × Bytes} (e : ∀ j ∈ members x.S, x.front f (o j) (m j) j = some (.ok (a j))) (rest : ℕ → Bytes) :
    (∀ j ∈ members x.S, (a j).2.length = 37 * f.keepers x.p ∧ (f.bodies x.p = 0 → (a j).1.chain = (o j).chain)) ∧
    ∃ keys, keeperKeys ((rising x.S).map fun j => x.head f (o j) (m j) j ++ ((a j).2 ++ rest j)) (32 * f.keys x.p) (f.keepers x.p) = some keys ∧
      ((rising x.S).map (o · |>.chain)).mapIdx (fun j ch => keys[j]?.elim ch (chainKept ch)) = (rising x.S).map (a · |>.1.chain) := by
  have mid := h.mid
  have len := h.due_length
  by_cases c : Three x.p ∧ 0 < f.bodies x.p
  swap
  · have e' : ∀ j ∈ members x.S, a j = (x.picked f (o j) (m j) j, []) := fun j hj => by
      have e := e j hj
      unfold front at e
      split at e
      · rename_i w l q
        rw [if_neg fun t => c ⟨t, by rw [← len, ← List.length_map (x.wait (m j) j), q]; simp⟩] at e
        exact pure_ok.1 e
      · exact pure_ok.1 e
    rw [Live.keepers, if_neg c]
    refine ⟨fun j hj => by rw [e' j hj]; exact ⟨rfl, fun _ => rfl⟩, [], rfl, List.ext_getElem (by simp) fun l h1 h2 => ?_⟩
    rw [List.length_map] at h2
    simp [e' _ (mem_iff.1 (List.getElem_mem h2)), Scene.picked]
  obtain ⟨y₀, ys, q⟩ := List.exists_cons_of_length_pos (len ▸ c.2)
  have e' : ∀ j ∈ members x.S, (x.picked f (o j) (m j) j).keepers (x.s j) (x.wait (m j) j y₀) ((x.due f).map (x.wait (m j) j)) = some (.ok (a j)) :=
    fun j hj => by have e := e j hj; simp only [front, q, List.map_cons, if_pos c.1] at e; rwa [q]
  have row := mid.team.row.1
  have fe : x.p.f.val = x.g.profile.f.val := rfl
  have G : ((rising x.S).take (x.p.f.val + 1)).length = x.p.f.val + 1 := by
    rw [List.length_take, mid.team.signers.1]; have := row.sizes; omega
  have size : ∀ j ∈ members x.S, (a j).2.length = 37 * (x.p.f.val + 1) := fun j hj => by
    obtain ⟨g1, g2, g3⟩ := h.own hj
    rw [fe, ← row.late]
    exact (Lists.kp_keepers_length (j := j) row.served ⟨g3 ▸ mid.team.signers.1, g3 ▸ mid.team.signers.2, g3 ▸ (mem_members.1 hj).2, fun c => absurd c row.loose⟩ (by rw [g1]) (e' j hj)).2
  have m0 : m₀ x.p = P := if_pos c.1
  let kits := (x.due f).map fun y => ((x.shared y.2).rid, x.positions[y.2]!.2.2, x.number y.2 y.1)
  obtain ⟨k1, k2⟩ := keepers_add mid.team x.aes (v := fun n => ((kits.map (·.2.2))[n]! : ℕ)) (i := f.opened) (c := f.bodies x.p)
    (answers := (rising x.S).map fun j => x.head f (o j) (m j) j ++ ((a j).2 ++ rest j)) (at' := 32 * f.keys x.p) (fun n hn => by
      have hn' : n < (x.due f).length := len ▸ hn
      obtain ⟨-, -, a3⟩ := mem_span (List.getElem_mem hn')
      have i : (x.due f)[n].2 = f.opened + n := by simp [due, span]
      have := mid.numbers _ _ a3
      rw [m0, i] at this
      rw [getElem!_pos _ n (by simpa [kits] using hn'), List.getElem_map, List.getElem_map, i]
      exact this)
    kits (fun j => x.wait (m j) j y₀) (fun j => (x.due f).map (x.wait (m j) j)) a ((x.shared y₀.2).rid, x.positions[y₀.2]!.2.2, x.number y₀.2 y₀.1)
    (by simp [kits, len]) (by simp [kits, q]) (fun j hj => ⟨(mid.lists j hj).2.2, by simp [q], by simp [kits, wait], e' j hj⟩)
    (by rw [G]; exact cut_mid _ _ _ _ fun j hj => ⟨h.head_length (mem_iff.1 hj), size j (mem_iff.1 hj)⟩)
  rw [G] at k1
  rw [Live.keepers, if_pos c, row.late]
  refine ⟨fun j hj => ⟨size j hj, by omega⟩, _, k1, List.ext_getElem (by simp) fun l h1 h2 => ?_⟩
  rw [List.length_map] at h2
  have hl := mem_iff.1 (List.getElem_mem h2)
  rw [List.getElem_mapIdx, List.getElem_map, List.getElem_map, List.getElem?_map]
  by_cases d : l < x.p.f.val + 1
  · rw [List.getElem?_take_of_lt d, List.getElem?_eq_getElem h2, Option.map_some, Option.elim_some,
      k2 _ (List.mem_take_iff_getElem.2 ⟨l, by omega, rfl⟩), List.sum_eq_zero, add_zero]
    · rfl
    · intro t ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_zipIdx] at hn
      simp only [List.getElem_zipIdx, Nat.zero_add]
      have : (kits.map (·.2.2))[n]! = kits[n].2.2 := by rw [getElem!_pos _ n (by simpa using hn), List.getElem_map]
      rw [this, sub_self, Large.inSix, map_zero, mul_zero]
  · rw [List.getElem?_eq_none (G.trans_le (not_lt.1 d)), Option.map_none, Option.elim_none, (keepers_state (e' _ hl)).2]
    · rfl
    · rw [(h.own hl).1, (h.own hl).2.1, (mid.team.own _ hl).2.2.1, row.late]
      intro t
      obtain ⟨n, hn, t⟩ := List.mem_take_iff_getElem.1 t
      have := (rising_nodup x.S).getElem_inj_iff.1 t
      omega
/-- The masked numbers give the next reply. -/
theorem Awaits.masked {z : ℕ → Bytes} (e : ∀ j ∈ members x.S, x.back f (o j) (m j) j = some (z j)) (pre : ℕ → Bytes) {at' : ℕ}
    (len : ∀ j ∈ members x.S, (pre j).length = at') : (∀ j ∈ members x.S, (z j).length = (f.masks x.p * 49 + 7) / 8) ∧
    maskedSums ((rising x.S).map fun j => pre j ++ z j) at' (f.masks x.p) =
      some (pack 49 ((f.picks.zipIdx.drop (f.opened + f.bodies x.p)).map fun y => x.number y.2 y.1)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := h.sizes
  have cut : ((rising x.S).map fun j => pre j ++ z j).map (·.drop at') = (rising x.S).map z := by
    rw [List.map_map]; exact List.map_congr_left fun j hj => List.drop_left' (len j (mem_iff.1 hj))
  unfold back at e
  unfold Live.masks
  by_cases c : Three x.p
  · simp only [if_pos c] at e ⊢
    have m0 : m₀ x.p = P := if_pos c
    let v := (f.picks.zipIdx.drop f.named).map fun y => x.number y.2 y.1
    have lv : v.length = f.asked := by simp [v]; omega
    have get : ∀ n (hn : n < f.asked), v[n]! = x.number (f.named + n) (f.picks[f.named + n]'(by omega)) := fun n hn => by
      rw [getElem!_pos _ n (by omega)]; simp [v]
    refine ⟨fun j hj => Lists.kp_masks_length (e j hj), ?_⟩
    rw [masks_add h.mid.team (v := fun n => (v[n]! : ℕ)) (i := f.named) (fun n hn => by
      have := h.mid.numbers (f.named + n) (f.picks[f.named + n]'(by omega)) (by simp)
      rw [m0] at this
      rw [get n hn]; exact this) (by rw [cut]; exact mapM_map _ _ fun j hj => e j (mem_iff.1 hj)), s7 c]
    refine congrArg (some <| pack 49 ·) (List.ext_getElem (by simp; omega) fun n h1 h2 => ?_)
    rw [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, ZMod.val_natCast_of_lt (by rw [get n h1, ← m0]; exact number_lt _ _), getElem!_pos _ n (by omega)]
  · simp only [if_neg c, Option.some.injEq] at e ⊢
    refine ⟨fun j hj => by rw [← e j hj]; rfl, ?_⟩
    rw [maskedSums, cut, mapM_of_map _ _ (fun _ => []) fun j hj => by rw [← e j (mem_iff.1 hj)]; exact unpackP_pack (l := []) (by simp),
      List.drop_eq_nil_of_le (by have := s4 c; have := s8 c; simp; omega)]
    rfl
end Scene

theorem rounds_holds : Rounds := by
  intro x b f reply o m h
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := h.sizes
  have held := fun i hi => (h.ready.1.items i hi).1
  refine ⟨fun j hj e c => ?_, fun y r hy sound e => ?_⟩
  · rw [h.step_eq hj] at c
    rcases Lists.bind_some.1 c with ⟨_, c, -⟩ | ⟨a, ea, c⟩
    · exact Scene.front_ok c
    rcases Lists.bind_some.1 c with ⟨_, c, -⟩ | ⟨_, -, c⟩
    · rw [Scene.front_state ea] at c
      exact Scene.bodies_ok held (by omega) hj _ _ (fun l => { x.picked f (o l) (m l) l with chain := a.1.chain }) (by omega)
        (h.mid.chain fun _ _ => rfl) _ c
    · simp only [Lists.bind_some, drawn_some, pure_some] at c
      rcases c with ⟨_, ⟨_, -, c⟩, -⟩ | ⟨_, -, c⟩ <;> cases c
  have hy' := fun j hj => (h.step_eq hj).symm.trans (hy j hj)
  simp only [Lists.bind_ok, drawn_ok, pure_ok] at hy'
  choose! a ea t et z ez ey using hy'
  let hd j := x.head f (o j) (m j) j
  have answers : (rising x.S).map (y · |>.1) = (rising x.S).map fun j => hd j ++ ((a j).2 ++ ((t j).2 ++ z j)) :=
    List.map_congr_left fun j hj => by rw [ey j (mem_iff.1 hj)]
  obtain ⟨la, keys, ek, chains⟩ := h.kept ea fun j => (t j).2 ++ z j
  have mid : x.Mid f.d f.picks f.opened (a · |>.1) := h.mid.chain fun j hj => Scene.front_state (ea j hj)
  let b₁ : Board := { b with run := none, counts := { b.counts with bodies := b.counts.bodies + f.bodies x.p, masked := b.counts.masked + f.masks x.p } }
  obtain ⟨mid', ft, cs, ch, opens⟩ := Scene.opens_all (x := x) (by omega) ((rising x.S).map (y · |>.1)) (f.bodies x.p) f.opened (a · |>.1) b₁
    { f with chains := (rising x.S).map (a · |>.1.chain) } (f.bodiesFrom x.p) (fun j => hd j ++ (a j).2) z t (by omega) mid
    ⟨h.ready.1.key, h.ready.1.items, h.ready.1.task⟩ ⟨rfl, rfl, h.view.2.1, rfl, rfl⟩
    (fun c hc => let ⟨a1, a2, a3⟩ := Scene.mem_span hc; sound c.2 a1 a2 c.1 a3)
    (fun j hj => ⟨et j hj, by rw [List.length_append, h.head_length hj, (la j hj).1]; rfl⟩)
    (answers.trans (List.map_congr_left fun j _ => by simp only [List.append_assoc]))
  have pre : ∀ j ∈ members x.S, (hd j ++ ((a j).2 ++ (t j).2)).length = f.masksFrom x.p := fun j hj => by
    rw [List.length_append, List.length_append, h.head_length hj, (la j hj).1, (ft j hj).2.1, Live.masksFrom, Live.bodiesFrom, Nat.add_assoc]
  obtain ⟨lz, sums⟩ := h.masked ez (fun j => hd j ++ ((a j).2 ++ (t j).2)) pre
  rw [show ((rising x.S).map fun j => hd j ++ ((a j).2 ++ (t j).2) ++ z j) = (rising x.S).map (y · |>.1) from
    (answers.trans (List.map_congr_left fun j _ => by simp only [List.append_assoc])).symm] at sums
  rw [← answers] at ek
  have shown : f.shown ≠ [] := fun c => by have := Scene.shown_length (x := x); rw [← h.view.2.2.2.1, c] at this; cases this
  have sizes : Sizes ((rising x.S).map (y · |>.1)) x.p.t.val (f.answerBytes x.p) := ⟨by rw [List.length_map, mid.team.signers.1], fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    have hj := mem_iff.1 hj
    rw [ey j hj, Live.answerBytes, if_neg shown, ← pre j hj, ← lz j hj]
    simp only [List.length_append, hd]; omega⟩
  have state : ∀ j ∈ members x.S, (y j).2.1 = { x.picked f (o j) (m j) j with chain := (t j).1.chain, accept := (t j).1.accept } := fun j hj => by
    rw [ey j hj, (ft j hj).1, Scene.front_state (ea j hj)]
  have read : ∀ ch', ch' = (if f.opened + f.bodies x.p = 0 then [] else (rising x.S).map (y · |>.2.1.chain)) →
      x.Read b { f with opened := f.opened + f.bodies x.p, chains := ch' } (pack 49 ((f.picks.zipIdx.drop (f.opened + f.bodies x.p)).map fun y => x.number y.2 y.1))
      (y · |>.2.1) (y · |>.2.2) := fun ch' e => by
    have v := h.view
    refine ⟨⟨h.ready.1.key, fun i hi => ⟨(held i hi).congr fun j hj n => ?_, (h.ready.1.items i hi).2⟩, h.ready.1.task⟩, ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1⟩, h.plain,
      ⟨s6, s2, s3, fun c => by have := s4 c; have := s8 c; show f.opened + f.bodies x.p = f.named + f.asked; omega, s5⟩, fun i y => h.picked,
      ⟨mid.team.row, mid.team.keys, mid.team.signers, fun j hj => by rw [ey j hj]; exact mid'.team.own j hj,
        fun j hj => by rw [ey j hj]; exact mid'.team.plain j hj, mid.team.alone⟩,
      (if_neg (by show ¬ f.named + f.asked = 0; omega)).symm, fun j hj => ?_,
      fun i w hw => (mid'.numbers i w hw).congr (fun j hj => by beta_reduce; rw [ey j hj]) rfl, e⟩
    · rw [ey j hj]
      unfold Scene.left; split
      · exact marked_keeps ..
      · exact ⟨rfl, rfl⟩
    · obtain ⟨l1, l2, l3, l4, -, l6, -, -, l9⟩ := h.lists j hj
      have acc := (mid'.lists j hj).2.2
      rw [state j hj]
      refine ⟨l1, l2, l3, l4, rfl, ?_, acc, ?_, fun c => ?_⟩
      · simp [Scene.picked, l6, s5]
      · rw [if_neg (by show ¬ f.named + f.asked = 0; omega)]; exact ⟨Nat.succ_ne_zero _, rfl⟩
      · have c : f.opened + f.bodies x.p = 0 := c
        show (t j).1.chain = _
        rw [(ft j hj).2.2.1 (by omega), (la j hj).2 (by omega), l9 (by omega)]
  have none := fun b' f' opens => round_none (b' := b') (f' := f') h.ready.1.task.1 h.ready.2.1 sizes shown ⟨fun c => Bool.false_ne_true (h.plain.1.symm.trans c.1), mid.team.row.1.bare.guarded⟩ ek opens rfl sums
  change match (Scene.span f.picks f.opened (f.bodies x.p)).find? fun c => x.verdict c.2 c.1 with | .none => _ | some c => _
  by_cases zero : f.bodies x.p = 0
  · have k0 : f.keys x.p = 0 := if_neg fun c => by omega
    have ks : keys = [] := by
      rw [show f.keepers x.p = 0 from if_neg fun c => by omega] at ek
      exact (Option.some.inj ek).symm
    have same : f.chains.mapIdx (fun j ch => ([] : List Bytes)[j]?.elim ch (chainKept ch)) = f.chains := List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [none b₁ { f with opened := f.opened + f.bodies x.p } (by
      rw [show f.bodies x.g.profile = 0 from zero, show f.keys x.g.profile = 0 from k0, ks, List.range_zero, List.map_nil, List.append_nil, same]
      simp only [b₁, zero]; rfl)] at e
    rw [show Scene.span f.picks f.opened (f.bodies x.p) = [] by rw [zero]; rfl, List.find?_nil]
    refine Scene.goes (read f.chains ?_) e
    rw [h.chains, zero, Nat.add_zero]
    split
    · rfl
    · exact List.map_congr_left fun j hj => by
        have hj := mem_iff.1 hj
        rw [ey j hj, (ft j hj).2.2.1 zero, (la j hj).2 zero]
  · have start := h.started (fun j => (a j).2 ++ ((t j).2 ++ z j)) (Nat.pos_of_ne_zero zero)
    rw [← answers] at start
    rw [← chains, ← start] at opens
    rcases ec : (Scene.span f.picks f.opened (f.bodies x.p)).find? fun c => x.verdict c.2 c.1 with _ | c <;> rw [ec] at opens ⊢
    · rw [none _ _ opens] at e
      refine Scene.goes (read _ ?_) e
      rw [if_neg (by omega)]
      exact List.map_congr_left fun j hj => by rw [ey j (mem_iff.1 hj)]
    · rw [round_some h.ready.1.task.1 h.ready.2.1 sizes shown ⟨fun c => Bool.false_ne_true (h.plain.1.symm.trans c.1), mid.team.row.1.bare.guarded⟩ ek opens rfl] at e
      refine ⟨fun j hj => let ⟨a, e1, e2, e3⟩ := (ft j hj).2.2.2.2 c (List.mem_of_find?_eq_some ec); ⟨by rw [ey j hj]; exact ⟨a, e1, e2⟩, e3⟩, cs, ch, ?_⟩
      generalize signature x.g x.μ (x.z c.2 c.1) c.1 = sig at e ⊢
      cases sig <;> exact (Option.some.inj e).symm
theorem unheld_holds : Unheld := fun x b f reply o m w h => by
  obtain ⟨d, t, e⟩ := h.digest
  exact ⟨h.ready, h.view, h.plain, h.picks, ⟨d, ⟨t.row, t.keys, t.signers, t.own, t.plain, t.alone⟩, e⟩, h.reply, h.lists, h.numbers, h.chains⟩

end Refine.Frazil.Honest
