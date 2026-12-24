import Graupel.Adaptive.Whole.Proof.MirrorFrame
/-! # The requests that fix w and open commitments on a view -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory Content Fixed Grows)
variable {E : Evaluator} {m m' m'' : Memory E}

/-- Batches, attempts and corruptions are as they were. -/
structure Still (m m' : Memory E) : Prop where
  (grows : Grows m m') (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (tries : m'.tries = m.tries)
  (marked : m'.book.marked = m.book.marked) (falling : m'.falling = m.falling) (next : m'.next = m.next)
theorem Still.refl (m : Memory E) : Still m m := ⟨.refl m, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Still.trans (g : Still m m') (g' : Still m' m'') : Still m m'' := ⟨grows_trans g.1 g'.1, g'.2.trans g.2, g'.3.trans g.3,
  g'.4.trans g.4, g'.5.trans g.5, g'.6.trans g.6, g'.7.trans g.7⟩
theorem Still.only (g : Still m m') (i) : Only i m m' := ⟨g.1, g.5, g.6, fun _ _ => by rw [g.2, g.3, g.4]; exact ⟨rfl, rfl, rfl⟩⟩
theorem Still.at' (g : Still m m') (j B a) : m'.at' j B a = m.at' j B a := by simp only [Memory.at', g.2, g.3, g.4]
theorem Still.live (g : Still m m') (j B a) : m'.live j B a = m.live j B a := by simp only [Memory.live, g.at', g.4]
theorem Still.took (g : Still m m') (j B a) : took m' j B a = took m j B a := by simp only [Mirror.took, g.4]
theorem Still.bare (g : Still m m') {i} (h : m.Bare i) : m'.Bare i :=
  ⟨fun s y e k q => g.grows.opened _ (h.1 s y (g.slot ▸ e) k q), fun B a u e => g.grows.opened _ (h.2 B a u (g.at' .. ▸ e))⟩
theorem settled_up (g : Grows m m') {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
  let ⟨H, e⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (g.settled _ _ H e)
namespace World
variable {G : World E} {l : List (HashInput E)} {A : Set (Digest × Attempt)} {γ : Gate.Record}
theorem Fixes.still {V} (h : Fixes m V) (g : Still m m') : Fixes m' V := fun W n ⟨j, a, e⟩ c a' u =>
  settled_up g.grows (h W n ⟨j, a, g.took .. ▸ e⟩ (fun k q b v => g.took .. ▸ c k (g.marked ▸ q) b v) a' u)
theorem Low.took (h : G.Low l A m γ) {j B a W} (e : took m j B a = some W) : W.toFixed = B ∧ a ∈ W.I ∧ HasView G.P l W ∧
    (B.rid G.P, a) ∈ A ∧ j ∈ B.t.signers ∧ G.T ≤ #B.t.signers ∧ (m.at' j B a).isSome ∧ ∀ a' ∈ W.I, Mirror.took m j B a' = some W := by
  obtain ⟨y, t, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a1, a2, -, ⟨u, a3, -⟩, a4⟩ := h.good.chain.asked t
  have s := h.good.slots.signer (Wide.at'_data a3).2.2.2.1
  exact ⟨a1, a2, (h.asked _ _ _ _ t).1, (h.asked _ _ _ _ t).2.2, s.1, s.2, Option.isSome_of_mem a3,
    fun a' v => by rw [Mirror.took, a4 a' v]; rfl⟩
theorem Low.honest (h : G.Low l A m γ) {S : Finset Party} (n : G.T ≤ #S) : (S \ m.book.marked).Nonempty :=
  card_pos.1 (by have := le_card_sdiff m.book.marked S; have : #m.book.marked < G.T := h.good.pads.few; omega)
/-- There is room under the cap for one more attempt. -/
theorem Low.room (h : G.Low l A m γ) (apart : Apart G.F l) (cap : A.ncard ≤ 2 ^ 60) {j B a W} (e : Mirror.took m j B a = some W)
    (n : m.settled B a = none) : m.count < caps.tries := by
  obtain ⟨L, nd, len, all⟩ := h.count
  have has (z) (u : z ∈ (B, a) :: L) : HasBatch G.P l z.1 ∧ (z.1.rid G.P, z.2) ∈ A := by
    rcases List.mem_cons.1 u with rfl | u
    · obtain ⟨a1, -, a2, a3, -⟩ := h.took e; exact ⟨a1 ▸ a2.1, a3⟩
    · obtain ⟨H, q⟩ := Option.isSome_iff_exists.1 (all z u)
      obtain ⟨-, -, -, ⟨k, hk⟩, W', -, -, t⟩ := h.good.pads.settled q
      obtain ⟨a1, -, a2, a3, -⟩ := h.took (t k hk); exact ⟨a1 ▸ a2.1, a3⟩
  have nd' : (((B, a) :: L).map fun z => (z.1.rid G.P, z.2)).Nodup :=
    (List.nodup_cons.2 ⟨fun u => by simpa [n] using all _ u, nd⟩).map_on fun x u y v q =>
      Prod.ext (batch_inj apart (has x u).1 (has y v).1 (Prod.mk.inj q).1) (Prod.mk.inj q).2
  have le := Set.ncard_le_ncard (s := ↑(((B, a) :: L).map fun z => (z.1.rid G.P, z.2)).toFinset) (t := A) (fun x u => by
    obtain ⟨z, v, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 u); exact (has z v).2)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd', List.length_map, List.length_cons, len] at le
  show _ < 2 ^ 60
  omega
theorem settle_still (good : Wide.Good G.P m) (W a) : Still m (G.ask m γ (.settle W a)).2.1 := by
  refine ⟨good.grows (G.ask_step ..), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ask, ans_settle] <;> dsimp only <;> split_ifs <;>
    first | rfl | exact Book.all_marked ..
theorem unseal_still (good : Wide.Good G.P m) (k B a) : let m' := (G.ask m γ (.unseal k B a)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ m'.book.seen = m.book.seen ∧ m'.book.out = m.book.out ∧
      ∀ u ∈ m.at' k B a, k ∈ (m.settled B a).getD ∅ ∨ m.falling = some k → m'.opened u.2.1 := by
  have g := good.grows (G.ask_step m γ (.unseal k B a))
  obtain ⟨v, -, q⟩ := m.reads_eq (P := G.P) k B a
  unfold Memory.reads at q
  revert g; rw [ask, ans_unseal]; split
  · rename_i u h c e
    dsimp only; rw [q]
    split_ifs with f f' <;> intro g
    · exact ⟨⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun u' e' _ => by cases e.symm.trans e'; simp⟩
    · exact ⟨⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun u' e' _ => by cases e.symm.trans e'; simp⟩
    · exact ⟨.refl m, rfl, rfl, rfl, fun u' e' p => by cases e.symm.trans e'; exact by_contra fun n => f ⟨n, p⟩⟩
  · rename_i e; exact fun _ => ⟨.refl m, rfl, rfl, rfl, fun u e' => nomatch e.symm.trans e'⟩
theorem Opens.step {V V'} (h : Opens m V) (g : Still m m') (s : m'.settled = m.settled)
    (new : ∀ B a, ∀ H ∈ m.settled B a, ∀ k ∈ H, ¬ V' B a k → V B a k → ∀ u ∈ m.at' k B a, m'.opened u.2.1) : Opens m' V' :=
  fun B a H e k q n u v => by
    rw [s] at e; rw [g.at'] at v
    by_cases c : V B a k
    exacts [new B a H e k q n c u v, g.grows.opened _ (h B a H e k q c u v)]
theorem noDraw_tidy (W : Content E) : NoDraw (tidy W) :=
  noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ => noDraw_forM (fun _ => noDraw_forM (fun _ => noDraw_call _) _) _
/-- After these requests the view W is tidy, and all else is as it was. -/
theorem tidy_run (keeps : Keeps) (apart : Apart G.F l) (cap : A.ncard ≤ 2 ^ 60) (low : G.Low l A m γ) (bare : ∀ i ∈ m.falling, m.Bare i)
    (opens : Opens m fun _ _ _ => False) (W : Content E) {V : Content E → Prop} (fixes : Fixes m fun W' => V W' ∨ W' = W) :
    let r := (go G.below (tidy W) (m, γ)).2
    G.Low l A r.1 r.2 ∧ Still m r.1 ∧ Fixes r.1 V ∧ Opens r.1 fun _ _ _ => False := by
  have one := go_forM G.below (f := fun a => wide (.settle W a)) (fun rest t => G.Low l A t.1 t.2 ∧ Still m t.1 ∧
      Opens t.1 (fun B a _ => B = W.toFixed ∧ a ∈ W.I) ∧
      ((∃ j a, took m j W.toFixed a = some W) → Closed m W → ∀ a ∈ W.I, a ∈ rest ∨ (t.1.settled W.toFixed a).isSome))
    (fun a rest ⟨m₁, γ₁⟩ ⟨h1, h2, h3, h4⟩ => by
      have st := settle_still (γ := γ₁) h1.good W a
      rw [go_wide]
      refine ⟨keeps _ G l A m₁ γ₁ _ apart h1 trivial, h2.trans st, fun B b H e k q n u v => ?_, fun ⟨j, b, e⟩ c a' u => ?_⟩
      · rw [st.at'] at v
        refine st.grows.opened _ (h3 B b H ?_ k q n u v)
        rw [ask, ans_settle] at e; dsimp only at e; split_ifs at e with f
        · by_cases c : B = W.toFixed
          · subst c
            by_cases c' : b = a
            · exact (n ⟨rfl, c' ▸ f.1⟩).elim
            · simpa [update_of_ne c'] using e
          · simpa [update_of_ne c] using e
        · exact e
      · rcases h4 ⟨j, b, e⟩ c a' u with q | q
        swap; · exact .inr (settled_up st.grows q)
        rcases List.mem_cons.1 q with rfl | q
        swap; · exact .inl q
        cases n : m₁.settled W.toFixed a' with
        | some H => exact .inr (settled_up st.grows (Option.isSome_of_mem n))
        | none =>
          have ne := h1.honest (low.took e).2.2.2.2.2.1
          have all (k) (hk : k ∈ W.t.signers \ m₁.book.marked) : took m₁ k W.toFixed a' = some W := h2.took .. ▸ c k (h2.marked ▸ hk) a' u
          have f : Settles m₁ W a' := ⟨u, n, ne, all, fun i v => h2.bare (bare i (h2.falling ▸ v)),
            h1.room apart cap (all _ ne.choose_spec) n⟩
          exact .inr (by rw [ask, ans_settle, if_pos f]; simp)) W.I.sort (s := (m, γ))
    ⟨low, .refl m, fun B a H e k q _ => opens B a H e k q id, fun _ _ a u => .inl ((mem_sort _).2 u)⟩
  rw [tidy, go_bind]
  generalize (go G.below (W.I.sort.forM fun a => wide (.settle W a)) (m, γ)).2 = t at one ⊢
  obtain ⟨h1, h2, h3, h4⟩ := one
  have two := go_forM G.below (f := fun a => (W.t.signers.sort (· ≤ ·)).forM fun k => wide (.unseal k W.toFixed a))
    (fun rest u => G.Low l A u.1 u.2 ∧ Still t.1 u.1 ∧ Opens u.1 fun B a _ => B = W.toFixed ∧ a ∈ rest)
    (fun a rest u ⟨g1, g2, g3⟩ => by
      have := go_forM G.below (f := fun k => wide (.unseal k W.toFixed a)) (fun left v => G.Low l A v.1 v.2 ∧ Still t.1 v.1 ∧
          Opens v.1 fun B b k => B = W.toFixed ∧ (b ∈ rest ∨ b = a ∧ k ∈ left))
        (fun k left ⟨m₁, γ₁⟩ ⟨f1, f2, f3⟩ => by
          obtain ⟨s1, s2, -, -, s3⟩ := unseal_still (γ := γ₁) f1.good k W.toFixed a
          rw [go_wide]
          refine ⟨keeps _ G l A m₁ γ₁ _ apart f1 trivial, f2.trans s1, f3.step s1 s2 fun B b H e j q n c y v => ?_⟩
          obtain ⟨rfl, c | ⟨rfl, c⟩⟩ := c
          · exact (n ⟨rfl, .inl c⟩).elim
          rcases List.mem_cons.1 c with rfl | c
          · exact s3 y v (.inl (by rw [Option.mem_def.1 e]; exact q))
          · exact (n ⟨rfl, .inr ⟨rfl, c⟩⟩).elim) W.t.signers.sort (s := u)
        ⟨g1, g2, fun B b H e k q n => g3 B b H e k q fun ⟨c, d⟩ => n ⟨c, (List.mem_cons.1 d).symm.imp id fun d =>
          ⟨d, (mem_sort _).2 (by subst c; exact (g1.good.pads.settled e).2.1 q)⟩⟩⟩
      exact ⟨this.1, this.2.1, fun B b H e k q n => this.2.2 B b H e k q fun ⟨c, d⟩ => n ⟨c, d.resolve_right fun d => nomatch d.2⟩⟩)
    W.I.sort (s := t) ⟨h1, .refl _, fun B a H e k q n => h3 B a H e k q fun ⟨c, d⟩ => n ⟨c, (mem_sort _).2 d⟩⟩
  have st := h2.trans two.2.1
  refine ⟨two.1, st, fun W' n e c a u => ?_, fun B a H e k q _ => two.2.2 B a H e k q fun c => nomatch c.2⟩
  by_cases q : W' = W
  · subst q
    obtain ⟨j, b, e⟩ := e
    exact settled_up two.2.1.grows ((h4 ⟨j, b, st.took .. ▸ e⟩ (fun k v b w => st.took .. ▸ c k (st.marked ▸ v) b w) a u).resolve_left nofun)
  · exact fixes.still st W' (fun v => v.elim n q) e c a u
end World
end Graupel.Falls.Mirror
