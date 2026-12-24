import Graupel.Moves.Proof.MirrorFrame
/-! # Across resharing: the requests that fix w and open commitments on a view -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory Content Fixed Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {m m' : Memory E L}

/-- The state below differs in the record of the gate alone. -/
def Base.Near (b b' : Base L) : Prop := ∃ γ, b' = { b with gate := γ }
theorem Base.Near.refl (b : Base L) : b.Near b := ⟨b.gate, rfl⟩
theorem Base.Near.trans {b b' b'' : Base L} (h : b.Near b') (h' : b'.Near b'') : b.Near b'' := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact ⟨_, rfl⟩
namespace World
variable {G : World E L kem} {l : List (Hashed E L)} {A : Set (Digest × Attempt)} {C : PrfInput → Prop} {b : Base L}
theorem Fixes.still {V} (h : Fixes m V) (g : Still m m') : Fixes m' V := fun W n ⟨j, a, e⟩ c a' u =>
  settled_up g.grows (h W n ⟨j, a, g.took .. ▸ e⟩ (fun k q b v => g.took .. ▸ c k (g.marked _ ▸ q) b v) a' u)
theorem Low.took (h : G.Low l A C m b) {j B a W} (e : took m j B a = some W) : W.toFixed = B ∧ a ∈ W.I ∧ G.HasView l W ∧
    (B.rid G.P, a) ∈ A ∧ j ∈ B.t.signers ∧ L.t B.t.c ≤ #B.t.signers ∧ (m.at' j B a).isSome ∧ ∀ a' ∈ W.I, Mirror.took m j B a' = some W := by
  obtain ⟨y, t, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨a1, a2, -, ⟨u, a3, -⟩, a4⟩ := h.good.chain.asked t
  have s := h.good.slots.signer (Wide.at'_data a3).2.2.2.1
  exact ⟨a1, a2, (h.asked _ _ _ _ t).1, (h.asked _ _ _ _ t).2.2, s.1, s.2, Option.isSome_of_mem a3,
    fun a' v => by rw [Mirror.took, a4 a' v]; rfl⟩
theorem Low.honest (h : G.Low l A C m b) {c : L.Place} {S : Finset Party} (n : L.t c ≤ #S) : (S \ (m.book c).marked).Nonempty :=
  card_pos.1 (by have := le_card_sdiff (m.book c).marked S; have := h.good.pads.few c; omega)
/-- There is room under the cap for one more attempt. -/
theorem Low.room (h : G.Low l A C m b) (apart : G.Apart l) (cap : A.ncard ≤ 2 ^ 60) {j B a W} (e : Mirror.took m j B a = some W)
    (n : m.settled B a = none) : m.count < caps.tries := by
  obtain ⟨K, nd, len, all⟩ := h.count
  have has (z) (u : z ∈ (B, a) :: K) : G.HasBatch l z.1 ∧ (z.1.rid G.P, z.2) ∈ A := by
    rcases List.mem_cons.1 u with rfl | u
    · obtain ⟨a1, -, a2, a3, -⟩ := h.took e; exact ⟨a1 ▸ a2.1, a3⟩
    · obtain ⟨H, q⟩ := Option.isSome_iff_exists.1 (all z u)
      obtain ⟨-, -, -, ⟨k, hk⟩, W', -, -, t⟩ := h.good.pads.settled q
      obtain ⟨a1, -, a2, a3, -⟩ := h.took (t k hk); exact ⟨a1 ▸ a2.1, a3⟩
  have nd' : (((B, a) :: K).map fun z => (z.1.rid G.P, z.2)).Nodup :=
    (List.nodup_cons.2 ⟨fun u => by simpa [n] using all _ u, nd⟩).map_on fun x u y v q =>
      Prod.ext (batch_inj apart (has x u).1 (has y v).1 (Prod.mk.inj q).1) (Prod.mk.inj q).2
  have le := Set.ncard_le_ncard (s := ↑(((B, a) :: K).map fun z => (z.1.rid G.P, z.2)).toFinset) (t := A) (fun x u => by
    obtain ⟨z, v, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 u); exact (has z v).2)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd', List.length_map, List.length_cons, len] at le
  show _ < 2 ^ 60
  omega
theorem settle_still (good : Wide.Good G.P m) (W a) : Still m (G.ask m b (.settle W a)).2.1 := by
  refine ⟨good.grows (G.ask_step ..), ?_, ?_, ?_, fun c => ?_, ?_, ?_, ?_⟩ <;> rw [ans_settle] <;> dsimp only <;> split_ifs <;>
    first | rfl | exact m.booked_marked (Book.all_marked ..) c
theorem unseal_still (good : Wide.Good G.P m) (k B a) : let m' := (G.ask m b (.unseal k B a)).2.1
    Still m m' ∧ m'.settled = m.settled ∧ (∀ c, (m'.book c).seen = (m.book c).seen) ∧ (∀ c, (m'.book c).out = (m.book c).out) ∧
      ∀ u ∈ m.at' k B a, k ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, k) → m'.opened u.2.1 := by
  have g := good.grows (G.ask_step m b (.unseal k B a))
  obtain ⟨v, -, q⟩ := m.reads_eq (P := G.P) k B a
  revert g; rw [ans_unseal]; split
  · rename_i u h c e
    dsimp only; rw [q]
    split_ifs with f f' <;> intro g
    · exact ⟨⟨g, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl, fun _ => rfl, fun u' e' _ => by cases e.symm.trans e'; simp⟩
    · exact ⟨⟨g, rfl, rfl, rfl, m.booked_marked rfl, rfl, rfl, rfl⟩, rfl,
        m.booked_all (p := fun r k => k.seen = (m.book r).seen) rfl fun _ _ => rfl,
        m.booked_all (p := fun r k => k.out = (m.book r).out) rfl fun _ _ => rfl, fun u' e' _ => by cases e.symm.trans e'; simp⟩
    · exact ⟨.refl m, rfl, fun _ => rfl, fun _ => rfl, fun u' e' p => by cases e.symm.trans e'; exact by_contra fun n => f ⟨n, p⟩⟩
  · rename_i e; exact fun _ => ⟨.refl m, rfl, fun _ => rfl, fun _ => rfl, fun u e' => nomatch e.symm.trans e'⟩
theorem Opens.step {V V'} (h : Opens m V) (g : Still m m') (s : m'.settled = m.settled)
    (new : ∀ B a, ∀ H ∈ m.settled B a, ∀ k ∈ H, ¬ V' B a k → V B a k → ∀ u ∈ m.at' k B a, m'.opened u.2.1) : Opens m' V' :=
  fun B a H e k q n u v => by
    rw [s] at e; rw [g.at'] at v
    by_cases c : V B a k
    exacts [new B a H e k q n c u v, g.grows.opened _ (h B a H e k q c u v)]
theorem noDraw_tidy {CT : Type} (W : Content E L) : NoDraw (tidy (CT := CT) W) :=
  noDraw_bind (noDraw_forM (fun _ => noDraw_call _) _) fun _ => noDraw_forM (fun _ => noDraw_forM (fun _ => noDraw_call _) _) _
theorem near_ask (stays : Stays) (m b) (x : Wide.Call E L) (n : ∀ c y u, x ≠ .give c y u := by nofun) (n' : ∀ i, x ≠ .mark i := by nofun) :
    Base.Near b (G.ask m b x).2.2 := stays _ _ _ G m b x n n'
/-- After these requests the view W is tidy, and all else is as it was. -/
theorem tidy_run (keeps : Keeps) (stays : Stays) (apart : G.Apart l) (cap : A.ncard ≤ 2 ^ 60) (low : G.Low l A C m b)
    (bare : ∀ i ∈ m.falling, m.Bare i) (opens : Opens m fun _ _ _ => False) (W : Content E L) {V : Content E L → Prop}
    (fixes : Fixes m fun W' => V W' ∨ W' = W) (i ek mark v) : ∃ m' γ, go (G.chore i ek mark) (tidy W) (v, m, b) = ((), v, m', { b with gate := γ }) ∧
      G.Low l A C m' { b with gate := γ } ∧ Still m m' ∧ Fixes m' V ∧ Opens m' fun _ _ _ => False := by
  have one := go_forM (G.chore i ek mark) (f := fun a => wide (.settle W a)) (fun rest t => t.1 = v ∧ b.Near t.2.2 ∧ G.Low l A C t.2.1 t.2.2 ∧
      Still m t.2.1 ∧ Opens t.2.1 (fun B a _ => B = W.toFixed ∧ a ∈ W.I) ∧
      ((∃ j a, took m j W.toFixed a = some W) → Closed m W → ∀ a ∈ W.I, a ∈ rest ∨ (t.2.1.settled W.toFixed a).isSome))
    (fun a rest ⟨_, m₁, b₁⟩ ⟨h0, near, h1, h2, h3, h4⟩ => by
      have st := settle_still (b := b₁) h1.good W a
      rw [go_wide]
      refine ⟨h0, near.trans (near_ask stays _ _ _), keeps _ _ _ G l A C m₁ b₁ _ apart h1 trivial, h2.trans st, fun B c H e k q n u v => ?_,
        fun ⟨j, c, e⟩ d a' u => ?_⟩
      · rw [st.at'] at v
        refine st.grows.opened _ (h3 B c H ?_ k q n u v)
        rw [ans_settle] at e; dsimp only at e; split_ifs at e with f
        · by_cases d : B = W.toFixed
          · subst d
            by_cases c' : c = a
            · exact (n ⟨rfl, c' ▸ f.1⟩).elim
            · simpa [update_of_ne c'] using e
          · simpa [update_of_ne d] using e
        · exact e
      · rcases h4 ⟨j, c, e⟩ d a' u with q | q
        swap; · exact .inr (settled_up st.grows q)
        rcases List.mem_cons.1 q with rfl | q
        swap; · exact .inl q
        cases n : m₁.settled W.toFixed a' with
        | some H => exact .inr (settled_up st.grows (Option.isSome_of_mem n))
        | none =>
          have ne := h1.honest (low.took e).2.2.2.2.2.1
          have all (k) (hk : k ∈ W.t.signers \ (m₁.book W.t.c).marked) : took m₁ k W.toFixed a' = some W :=
            h2.took .. ▸ d k (h2.marked _ ▸ hk) a' u
          have f : Settles m₁ W a' := ⟨u, n, ne, all, fun i v => h2.bare (bare i (h2.falling ▸ v)),
            h1.room apart cap (all _ ne.choose_spec) n⟩
          exact .inr (by rw [ans_settle, if_pos f]; simp)) W.I.sort (s := (v, m, b))
    ⟨rfl, .refl b, low, .refl m, fun B a H e k q _ => opens B a H e k q id, fun _ _ a u => .inl ((mem_sort _).2 u)⟩
  rw [tidy, go_bind]
  generalize (go (G.chore i ek mark) (W.I.sort.forM fun a => wide (.settle W a)) (v, m, b)).2 = t at one ⊢
  obtain ⟨h0, near, h1, h2, h3, h4⟩ := one
  have two := go_forM (G.chore i ek mark) (f := fun a => (W.t.signers.sort (· ≤ ·)).forM fun k => wide (.unseal k W.toFixed a))
    (fun rest u => u.1 = v ∧ b.Near u.2.2 ∧ G.Low l A C u.2.1 u.2.2 ∧ Still t.2.1 u.2.1 ∧ Opens u.2.1 fun B a _ => B = W.toFixed ∧ a ∈ rest)
    (fun a rest u ⟨g0, gn, g1, g2, g3⟩ => by
      have := go_forM (G.chore i ek mark) (f := fun k => wide (.unseal k W.toFixed a)) (fun left y => y.1 = v ∧ b.Near y.2.2 ∧
          G.Low l A C y.2.1 y.2.2 ∧ Still t.2.1 y.2.1 ∧ Opens y.2.1 fun B c k => B = W.toFixed ∧ (c ∈ rest ∨ c = a ∧ k ∈ left))
        (fun k left ⟨_, m₁, b₁⟩ ⟨f0, fn, f1, f2, f3⟩ => by
          obtain ⟨s1, s2, -, -, s3⟩ := unseal_still (b := b₁) f1.good k W.toFixed a
          rw [go_wide]
          refine ⟨f0, fn.trans (near_ask stays _ _ _), keeps _ _ _ G l A C m₁ b₁ _ apart f1 trivial, f2.trans s1,
            f3.step s1 s2 fun B c H e j q n d y w => ?_⟩
          obtain ⟨rfl, d | ⟨rfl, d⟩⟩ := d
          · exact (n ⟨rfl, .inl d⟩).elim
          rcases List.mem_cons.1 d with rfl | d
          · exact s3 y w (.inl (by rw [Option.mem_def.1 e]; exact q))
          · exact (n ⟨rfl, .inr ⟨rfl, d⟩⟩).elim) W.t.signers.sort (s := u)
        ⟨g0, gn, g1, g2, fun B c H e k q n => g3 B c H e k q fun ⟨d, d'⟩ => n ⟨d, (List.mem_cons.1 d').symm.imp id fun d' =>
          ⟨d', (mem_sort _).2 (by subst d; exact (g1.good.pads.settled e).2.1 q)⟩⟩⟩
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun B c H e k q n => this.2.2.2.2 B c H e k q fun ⟨d, d'⟩ =>
        n ⟨d, d'.resolve_right fun d' => nomatch d'.2⟩⟩)
    W.I.sort (s := t) ⟨h0, near, h1, .refl _, fun B a H e k q n => h3 B a H e k q fun ⟨c, d⟩ => n ⟨c, (mem_sort _).2 d⟩⟩
  generalize go (G.chore i ek mark) (W.I.sort.forM fun a => (W.t.signers.sort (· ≤ ·)).forM fun k => wide (.unseal k W.toFixed a)) t = u at two ⊢
  obtain ⟨⟨⟩, _, m₂, _⟩ := u
  obtain ⟨rfl, ⟨γ, rfl⟩, low₂, st₂, open₂⟩ := two
  have st := h2.trans st₂
  refine ⟨m₂, γ, rfl, low₂, st, fun W' n e c a u => ?_, fun B a H e k q _ => open₂ B a H e k q fun c => nomatch c.2⟩
  by_cases q : W' = W
  · subst q
    obtain ⟨j, d, e⟩ := e
    exact settled_up st₂.grows ((h4 ⟨j, d, st.took .. ▸ e⟩ (fun k v d w => st.took .. ▸ c k (st.marked _ ▸ v) d w) a u).resolve_left nofun)
  · exact fixes.still st W' (fun v => v.elim n q) e c a u
end World
end Graupel.Reshare.Moves.Mirror
