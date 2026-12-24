import Sponge.ShortGraphB
import Sponge.FiveGraphA
/-! SHAKE128 on one block: the invariant of the simulator. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical Threshold.Sponge.Sh
open E2E (Y bytesOf unifT)
open Orc (under)
attribute [local irreducible] meets

variable {L : Nat} {T : List (St × St)}
theorem invS_one {f K : St} (h1 : wide zero = wide f) (h2 : inner K ≠ inner zero) : InvS L [(f, K)] (.start [(f, K)]) := by
  have e : Sim.start [(f, K)] = ⟨[(f, K)], [(K, [diff f zero]), (zero, [])]⟩ := rfl
  have fl : ∀ b ∈ [diff f zero], Flat b := flat_one h1
  have ne : wide K ≠ wide zero := fun k => h2 (wide_inner k)
  have rt : meets (zero, []) f := by unfold meets; rw [if_neg (by rw [is128_nil]; nofun)]; exact h1
  rw [e]
  refine ⟨by simp, by simp, List.suffix_refl _, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]
  · rintro _ (rfl | rfl) _ (rfl | rfl) - k
    · rfl
    · exact absurd k ne
    · exact absurd k.symm ne
    · rfl
  · exact List.nodup_cons.2 ⟨fun k => h2 (by rw [show K = zero from List.mem_singleton.1 k]), by simp⟩
  · rintro _ (rfl | rfl) -
    · exact fl
    · exact nofun
  · rintro _ (rfl | rfl) k
    · rw [not128 fl] at k; cases k
    · rw [is128_nil] at k; cases k
  · rintro _ rfl q (⟨n, hn, m, rfl⟩ | ⟨-, m, -⟩) -
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact absurd ((meets_wide m).trans h1.symm) ne
      · cases List.mem_singleton.1 hn; exact .inl rfl
    · rw [not128 fl] at m; cases m
  · rintro _ (rfl | rfl)
    · exact .inr ⟨h2, f, rfl, .inl ⟨(zero, []), List.mem_cons_of_mem _ List.mem_cons_self, rt, (List.nil_append _).symm⟩⟩
    · exact .inl rfl
theorem invS_start (hT : Start T) : InvS L T (.start T) := by
  rcases hT with rfl | rfl
  · have e : Sim.start [] = ⟨[], [(zero, [])]⟩ := rfl
    rw [e]
    refine ⟨by simp, by simp, List.suffix_refl _, by simp, by simp, fun n hn m hm _ _ => ?_, by simp, fun n hn _ => ?_, fun n hn k => ?_, nofun,
      fun n hn => .inl (List.mem_singleton.1 hn)⟩
    · rw [List.mem_singleton.1 hn, List.mem_singleton.1 hm]
    · rw [List.mem_singleton.1 hn]; exact nofun
    · rw [List.mem_singleton.1 hn, is128_nil] at k; cases k
  · exact invS_one wide_first inner_first.2
theorem askedS_start (hT : Start T) : (Sim.start T).asked5 = [] := by
  rcases hT with rfl | rfl
  · have e : Sim.start [] = ⟨[], [(zero, [])]⟩ := rfl
    rw [e]
    simp only [Sim.asked5, List.flatMap_cons, List.flatMap_nil, shows, parse_nil, List.append_nil]
  · have e : ∀ f K : St, parse [diff f zero] = none → (Sim.start [(f, K)]).asked5 = [] := fun f K h => by
      have e : Sim.start [(f, K)] = ⟨[(f, K)], [(K, [diff f zero]), (zero, [])]⟩ := rfl
      rw [e]
      simp only [Sim.asked5, List.flatMap_cons, List.flatMap_nil, shows, h, parse_nil, List.append_nil]
    exact e _ _ parse_first

variable {s : Sim}
theorem InvS.one (hs : InvS L T s) {x : St} {n m} (hn : n ∈ s.nodes) (hm : m ∈ s.nodes) (a : meets n x) (b : meets m x) : n = m := by
  have w := (meets_wide a).trans (meets_wide b).symm
  cases k : is128 m.2
  · exact hs.apart n hn m hm k w
  cases k' : is128 n.2
  · exact (hs.apart m hm n hn k' w.symm).symm
  unfold meets at a b
  rw [if_pos k'] at a
  rw [if_pos k] at b
  exact same_of_nodup hs.once hn hm (a.trans b.symm)
theorem InvS.first (hs : InvS L T s) {x : St} {n} (hn : n ∈ s.nodes) (a : meets n x) (h1 : inner x = inner zero)
    (h2 : is128 [diff x zero] = true) : False := by
  rcases hs.from_ n hn with rfl | ⟨k, -⟩
  · rw [not128 (flat_one (meets_wide a))] at h2; cases h2
  · exact k ((wide_inner (meets_wide a)).trans h1)
theorem InvS.short (hs : InvS L T s) {x : St} {q : List Bytes} : Five.next s x = some q ↔ s.Leads5 x q := by
  unfold Five.next
  split
  · rename_i n f
    have hn := List.mem_of_find?_eq_some f
    have a : meets n x := meets_iff.1 (List.find?_some (p := fun n : St × List Bytes =>
      if is128 n.2 = true then decide (n.1 = x) else decide (wide n.1 = wide x)) f)
    refine ⟨fun e => .inl ⟨n, hn, a, (Option.some.inj e).symm⟩, fun k => ?_⟩
    rcases k with ⟨m, hm, b, rfl⟩ | ⟨h1, h2, -⟩
    · rw [hs.one hn hm a b]
    · exact (hs.first hn a h1 h2).elim
  · rename_i f
    refine ⟨fun e => ?_, fun k => ?_⟩
    · split at e <;> cases e
      rename_i k
      exact .inr ⟨k.1, k.2.1, k.2.2, rfl⟩
    · rcases k with ⟨m, hm, b, -⟩ | ⟨h1, h2, h3, rfl⟩
      · exact absurd (meets_iff.2 b) (List.find?_eq_none.1 f m hm)
      · exact if_pos ⟨h1, h2, h3⟩
theorem InvS.leads_inj (hs : InvS L T s) {x w : St} {q} (a : s.Leads5 x q) (b : s.Leads5 w q) : x = w := by
  have mixed : ∀ {x w : St} {n}, n ∈ s.nodes → meets n x → is128 [diff w zero] = true → n.2 ++ [diff x n.1] = [diff w zero] → False :=
    fun {x w n} hn m k e => by
      obtain ⟨e1, e2⟩ := List.append_inj' (s₂ := []) e rfl
      obtain rfl : n = (zero, []) := same_of_nodup hs.paths hn hs.root e1
      rw [← e2, not128 (flat_one (meets_wide m))] at k
      cases k
  rcases a with ⟨n, hn, a, rfl⟩ | ⟨a1, a2, -, rfl⟩ <;> rcases b with ⟨m, hm, b, e⟩ | ⟨b1, b2, -, e⟩
  · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    obtain rfl : n = m := same_of_nodup hs.paths hn hm e1
    exact diff_inj (List.cons.inj e2).1 (wide_inner ((meets_wide a).symm.trans (meets_wide b)))
  · exact (mixed hn a b2 e).elim
  · exact (mixed hm b a2 e.symm).elim
  · exact diff_inj (List.cons.inj e).1 (a1.trans b1.symm)
/-- The path of a new call is the path of no node. -/
theorem InvS.path_new (hs : InvS L T s) {x : St} {q : List Bytes} (hx : s.known (true, x) = none) (hq : Five.next s x = some q) :
    q ∉ s.nodes.map (·.2) := fun k => by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 k
  have l := hs.short.1 hq
  rcases hs.from_ n hn with rfl | ⟨-, w, m, l'⟩
  · rcases l with ⟨_, -, -, e⟩ | ⟨-, -, -, e⟩
    · exact absurd e (by simp)
    · cases e
  · exact unknown_fwd hx _ m (hs.leads_inj l' l)
/-- The kind of a path: all blocks end in 32 zeros, or it is a path of SHAKE128. -/
theorem InvS.kind (_hs : InvS L T s) {x : St} {q : List Bytes} (_hq : Five.next s x = some q) (h : is128 q = false) :
    ∀ d M i, parse q = some (d, M, i) → rate d M ≤ 136 := fun d M i e => by
  have k : rate d M ≠ 168 := fun z => by
    obtain ⟨rfl, w⟩ := rate_168.1 z
    rw [← path_parse e, is128_path w] at h
    cases h
  have := rate_cases d M
  omega
theorem InvS.leads128 (hs : InvS L T s) {x : St} {q : List Bytes} (l : s.Leads5 x q) (h : is128 q = true) :
    ∃ M i, M.length < 168 ∧ q = path (.shake128, M, i) := by
  rcases l with ⟨m, hm, b, rfl⟩ | ⟨-, -, b, rfl⟩
  · cases c : is128 m.2
    · rw [not128 (List.forall_mem_append.2 ⟨hs.flat m hm c, flat_one (meets_wide b)⟩)] at h; cases h
    · obtain ⟨M, i, a, e⟩ := hs.tall m hm c
      unfold meets at b
      rw [if_pos c] at b
      exact ⟨M, i + 1, a, by rw [← b, diff_self, e, path_succ]⟩
  · obtain ⟨⟨d, M, i⟩, e⟩ := Option.isSome_iff_exists.1 b
    obtain ⟨rfl, a⟩ := parse_tall h e
    exact ⟨M, i, a, (path_parse e).symm⟩
theorem InvS.parse128 (hs : InvS L T s) {x : St} {q : List Bytes} (hq : Five.next s x = some q) (h : is128 q = true) :
    ∃ M i, M.length < 168 ∧ parse q = some (.shake128, M, i) := by
  obtain ⟨M, i, a, e⟩ := hs.leads128 (hs.short.1 hq) h
  exact ⟨M, i, a, e ▸ parse_short a i⟩
theorem InvS.state (hs : InvS L T s) {n} (hn : n ∈ s.nodes) : n.1 = zero ∨ n.1 ∈ s.states :=
  (hs.from_ n hn).imp (fun e => by rw [e]) fun ⟨_, _, m, _⟩ => snd_state m
theorem _root_.Threshold.Sponge.Sim.Leads5.mono {t : Sim} (h : ∀ n ∈ s.nodes, n ∈ t.nodes) {x q} (l : s.Leads5 x q) : t.Leads5 x q :=
  l.imp (fun ⟨n, hn, k⟩ => ⟨n, h n hn, k⟩) id
/-- A new pair that follows no node. -/
theorem InvS.loose (hs : InvS L T s) {x y : St} (hx : ∀ e ∈ s.pairs, e.1 ≠ x) (hy : ∀ e ∈ s.pairs, e.2 ≠ y)
    (hn : ∀ q, s.Leads5 x q → ¬q.length ≤ L) : InvS L T { s with pairs := (x, y) :: s.pairs } := by
  refine ⟨List.nodup_cons.2 ⟨fun k => ?_, hs.ins⟩, List.nodup_cons.2 ⟨fun k => ?_, hs.outs⟩, hs.base.trans (List.suffix_cons ..), hs.root,
    hs.paths, hs.apart, hs.once, hs.flat, hs.tall, fun e he q l b => ?_, fun n k => ?_⟩
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact hx e he j
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact hy e he j
  · rcases List.mem_cons.1 he with rfl | he
    · exact absurd b (hn q l)
    · exact hs.next e he q l b
  · exact (hs.from_ n k).imp id fun ⟨a, w, b, c⟩ => ⟨a, w, List.mem_cons_of_mem _ b, c⟩
/-- A new node. -/
theorem InvS.grow (hs : InvS L T s) {x a : St} {q} (u : s.known (true, x) = none) (hq : Five.next s x = some q) (h0 : inner a ≠ inner zero)
    (h1 : a ∉ x :: s.states) (h2 : ∀ m ∈ s.nodes, is128 m.2 = false → wide a ≠ wide m.1)
    (h3 : is128 q = false → ∀ v ∈ x :: s.states, wide a ≠ wide v) : InvS L T ⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ := by
  have l := hs.short.1 hq
  have up : ∀ n ∈ s.nodes, n ∈ (⟨(x, a) :: s.pairs, (a, q) :: s.nodes⟩ : Sim).nodes := fun _ => List.mem_cons_of_mem _
  refine ⟨List.nodup_cons.2 ⟨fun k => ?_, hs.ins⟩, List.nodup_cons.2 ⟨fun k => ?_, hs.outs⟩, hs.base.trans (List.suffix_cons ..),
    up _ hs.root, List.nodup_cons.2 ⟨hs.path_new u hq, hs.paths⟩, fun n hn m hm k w => ?_, List.nodup_cons.2 ⟨fun k => ?_, hs.once⟩,
    fun n hn k => ?_, fun n hn k => ?_, fun e he r j le => ?_, fun n k => ?_⟩
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact unknown_fwd u e he j
  · obtain ⟨e, he, j⟩ := List.mem_map.1 k; exact h1 (List.mem_cons_of_mem _ ((show e.2 = a from j) ▸ snd_state he))
  · rcases List.mem_cons.1 hn with rfl | hn <;> rcases List.mem_cons.1 hm with rfl | hm
    · rfl
    · exact absurd w (h2 m hm k)
    · rcases hs.state hn with z | z
      · exact absurd (wide_inner (z ▸ w.symm)) h0
      · exact absurd w.symm (h3 k _ (List.mem_cons_of_mem _ z))
    · exact hs.apart n hn m hm k w
  · obtain ⟨n, hn, j⟩ := List.mem_map.1 k
    have j : n.1 = a := j
    rcases hs.state hn with z | z
    · exact h0 (congrArg inner (j.symm.trans z))
    · exact h1 (List.mem_cons_of_mem _ (j ▸ z))
  · rcases List.mem_cons.1 hn with rfl | hn
    · rcases l with ⟨m, hm, b, rfl⟩ | ⟨-, b, -, rfl⟩
      · cases c : is128 m.2
        · exact List.forall_mem_append.2 ⟨hs.flat m hm c, flat_one (meets_wide b)⟩
        · rw [is128_more c] at k
          cases k
      · rw [b] at k; cases k
    · exact hs.flat n hn k
  · rcases List.mem_cons.1 hn with rfl | hn
    · exact hs.leads128 l k
    · exact hs.tall n hn k
  · have st : e.1 ∈ x :: s.states := (List.mem_cons.1 he).elim (fun z => z ▸ List.mem_cons_self) fun z => List.mem_cons_of_mem _ (fst_state z)
    have old : s.Leads5 e.1 r := by
      rcases j with ⟨n, hn, b, c⟩ | j
      · rcases List.mem_cons.1 hn with rfl | hn
        · cases k : is128 q
          · exact absurd (meets_wide b) (h3 k _ st)
          · unfold meets at b
            rw [if_pos k] at b
            exact absurd ((show a = e.1 from b) ▸ st) h1
        · exact .inl ⟨n, hn, b, c⟩
      · exact .inr j
    rcases List.mem_cons.1 he with rfl | he
    · obtain rfl : q = r := Option.some.inj (hq.symm.trans (hs.short.2 old))
      exact List.mem_cons_self
    · exact up _ (hs.next e he r old le)
  · rcases List.mem_cons.1 k with rfl | k
    · exact .inr ⟨h0, x, List.mem_cons_self, l.mono up⟩
    · exact (hs.from_ n k).imp id fun ⟨a, w, b, c⟩ => ⟨a, w, List.mem_cons_of_mem _ b, c.mono up⟩
theorem InvS.add (hs : InvS L T s) {p : PQ} {a : St} (hf : s.Fresh (NewS L) p a) : InvS L T (s.add (capped L) p a) := by
  rcases add_cases (capped L) s p a with ⟨-, k⟩ | ⟨u, c⟩
  · rwa [k]
  obtain ⟨h0, fr⟩ : NewS L s p a := hf.resolve_left (by rw [u]; nofun)
  have other : ¬s.makes5 L p → (∀ v ∈ p.2 :: s.states, wide a ≠ wide v) ∧ ∀ n ∈ s.nodes, wide a ≠ wide n.1 := fun z => by
    rw [if_neg z] at fr
    have f : ∀ v ∈ p.2 :: s.states, wide a ≠ wide v := fun v hv e => fr (List.mem_map.2 ⟨v, hv, e.symm⟩)
    exact ⟨f, fun n hn => (hs.state hn).elim (fun z e => h0 (wide_inner (z ▸ e))) fun z => f _ (List.mem_cons_of_mem _ z)⟩
  rcases c with ⟨x, rfl, hn, k⟩ | ⟨x, q, rfl, hq, k⟩ | ⟨y, rfl, k⟩ <;> rw [k]
  · have f := (other fun ⟨_, _, z, _⟩ => by rw [hn] at z; cases z).1
    exact hs.loose (unknown_fwd u) (fun e he j => f _ (List.mem_cons_of_mem _ (snd_state he)) (by rw [j])) fun q l b => by
      rw [capped_some.2 ⟨hs.short.2 l, b⟩] at hn; cases hn
  · cases c : is128 q
    · have f := other fun ⟨_, r, z, w⟩ => by
        obtain rfl : q = r := Option.some.inj (hq.symm.trans z)
        rw [c] at w; cases w
      exact hs.grow u (capped_some.1 hq).1 h0 (fun m => f.1 a m rfl) (fun m hm _ => f.2 m hm) fun _ => f.1
    · rw [if_pos ⟨rfl, q, hq, c⟩] at fr
      exact hs.grow u (capped_some.1 hq).1 h0 fr.1 fr.2 fun z => by rw [c] at z; cases z
  · have f := other fun z => nomatch z.1
    refine hs.loose (fun e he j => f.1 _ (List.mem_cons_of_mem _ (fst_state he)) (by rw [j])) (unknown_back u) fun q l _ => ?_
    rcases l with ⟨n, hn, b, -⟩ | ⟨b, -⟩
    · exact f.2 n hn (meets_wide b).symm
    · exact h0 b
theorem Fits.invS (hT : Start T) {O h} (hf : Fits (capped L) (NewS L) T O h) : InvS L T (replay (capped L) T h) := by
  induction h with
  | nil => exact invS_start hT
  | cons e h ih =>
    obtain ⟨p | p, a | a⟩ := e
    · exact ih hf.2
    · exact hf.elim
    · exact hf.elim
    · exact (ih hf.2.2.2).add hf.2.1
end Threshold.Sponge.Five
