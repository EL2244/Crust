import Consensus.Frazil.Statement.Client
import Consensus.Proof.Group
import Consensus.Proof.Start
/-! Passed, trusted and older headers lie on the true chain, and so the larger event has the bound of the client. -/
noncomputable section
namespace Consensus.Frazil
open Common Common.Threshold Classical
open scoped ENNReal

theorem format_holds : Format := by
  intro G h h'
  have drop : ∀ x : Header, (message G x).drop 8 = (digest (S G) x).1 := fun x => by
    unfold message
    exact List.drop_left' (length_be 8 _)
  refine ⟨?_, fun e => ?_⟩
  · unfold named
    rw [dif_pos (by rw [drop]; exact (digest (S G) h).2)]
    exact congrArg some (Subtype.ext (drop h))
  · obtain ⟨a, b⟩ := List.append_inj e (by rw [length_be, length_be])
    refine ⟨Fin.ext (be_inj 8 _ _ ?_ ?_ a), Subtype.ext b⟩
    · have := h.height.2; norm_num at this ⊢; omega
    · have := h'.height.2; norm_num at this ⊢; omega

section line
variable {G : Setting} {L : Log}

theorem launched {h : Header} (hh : Line G L h) : ∃ g, Did L (.launch g) := by
  rcases hh with e | ⟨k, T, s, hk, -⟩
  · exact ⟨_, e⟩
  · generalize T.turn = z at hk
    induction hk with
    | zero d => exact ⟨_, d⟩
    | succ _ _ _ _ _ _ _ ih => exact ih

theorem above_genesis (hS : Sound G L) {g x : Header} (hg : Did L (.launch g)) (hx : Line G L x) : Above G L g x := by
  rcases hx with e | ⟨k, T, s, hk, -, -, -, hon⟩
  · rw [launch_unique hS hg e]; exact .refl
  · exact (Root.above_genesis hS hg hk).trans hon.above

/-- Among hashed headers a header has one parent. -/
theorem parent_eq (hA : Consensus.Apart G L) {a b x : Header} (ha : Shown L a) (hb : Shown L b)
    (ea : x.parent = digest (S G) a) (eb : x.parent = digest (S G) b) : a = b :=
  Header.input_inj (congrArg Prod.snd (hA _ ha _ hb (ea.symm.trans eb)))

/-- What is fetched below a header of the true chain is its parent by a valid link. -/
theorem link_of_fetch (hS : Sound G L) (hA : Consensus.Apart G L) {x y : Header} (hx : Line G L x)
    (hf : Did L (.fetch x y)) : Link G y x ∧ Shown L y ∧ Shown L x := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hf
  obtain ⟨hxp, hx0⟩ := hS _ _ _ ht
  have hm : (Call.fetch x y, r) ∈ L := ht.subset (by simp)
  have hy : Shown L y := mem_hashed hm (by simp [Call.inputs])
  obtain ⟨g, hg⟩ := launched hx
  rcases Relation.ReflTransGen.cases_tail (above_genesis hS hg hx) with e | ⟨w, -, hw⟩
  · exact absurd (Fin.ext (e ▸ launch_height hS hg)) hx0
  · cases parent_eq hA hw.2.1 hy hw.1.1.2.1 hxp
    exact hw

variable (hS : Sound G L) (hC : Clean G L) (hA : Consensus.Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

theorem Passed.line {t : Header} (hp : Passed L t) : Line G L t := by
  obtain ⟨g, hg, he⟩ := hp
  induction he with
  | start => exact Or.inl hg
  | @turn T h c early _ he hd hq prem ih =>
    obtain ⟨hT, -⟩ := accept_facts hS (hd.mono he)
    obtain ⟨k, hk⟩ := Line.root hT ih
    rcases prem with hF | ⟨first, hf, hF, hR⟩
    · exact Or.inr ⟨k, T, early, hk, hT, he, hF,
        (accepted_on hS hC hA he hF hT.1 hL early (List.suffix_refl _) h ⟨_, hd⟩).1⟩
    · exact Or.inr ⟨k, T, first, hk, hT, hf, hF, settled_on hS hC hA hL (hd.mono he) hq hf hF hR⟩

theorem onChain {y : Header} (hy : Line G L y) : OnChain G L y := by
  obtain ⟨g, hg⟩ := launched hy
  refine ⟨Line.final hL hy, ⟨g, hg, above_genesis hS hg hy⟩, fun x hx => Line.cmp hS hC hA hL ?_ hy⟩
  exact hx.elim (fun o => o.line hS hC hA hL) fun p => p.line hS hC hA hL

theorem stands {x : Header} (hx : Line G L x) : Stands G L x := by
  refine ⟨onChain hS hC hA hL hx, fun older hb => ?_⟩
  induction older generalizing x with
  | nil =>
    refine ⟨by simp, fun ⟨y, hy, h0⟩ z hz => ?_⟩
    cases List.mem_singleton.1 hy
    rcases hz.height with e | e
    · simp [e]
    · rw [h0] at e; exact absurd e (Fin.not_lt_zero _)
  | cons y rest ih =>
    obtain ⟨hf, hb'⟩ := List.isChain_cons_cons.1 hb
    have hy := Line.parent hS hA hx hf
    have link := link_of_fetch hS hA hx hf
    obtain ⟨all, whole⟩ := ih hy hb'
    refine ⟨fun w hw => ?_, fun ⟨w, hw, h0⟩ z hz => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨onChain hS hC hA hL hy, .single link⟩
      · exact ⟨(all w hw).1, (all w hw).2.tail link⟩
    · rcases Relation.ReflTransGen.cases_tail hz with e | ⟨u, hu, hl⟩
      · simp [e]
      · cases parent_eq hA hl.2.1 link.2.1 hl.1.1.2.1 link.1.1.2.1
        refine List.mem_cons_of_mem _ (whole ?_ z hu)
        rcases List.mem_cons.1 hw with rfl | hw
        · have := link.1.1.1
          rw [h0] at this
          simp at this
        · exact ⟨w, hw, h0⟩

theorem views {ι : Type} {tests : List (ι × Digest × Log)}
    (held : ∀ a d early, (a, d, early) ∈ tests → early <:+ L ∧ Held G early d) : Views G L tests := by
  refine ⟨fun t ht => stands hS hC hA hL (ht.line hS hC hA hL), fun a d early hm hc => ?_⟩
  obtain ⟨he, hh⟩ := held a d early hm
  obtain ⟨h, e, htr, -⟩ := trusted_of_held hh hc
  exact ⟨h, e, htr, stands hS hC hA hL (Once.line hS hC hA hL ⟨early, he, htr⟩)⟩
end line

/-- The event that the lists bear. -/
def Bad (G : Setting) {ι : Type} (h : Header) (c : Record ι) : Prop :=
  ¬ Views G c.1 c.2 ∨ Tested G h c.2 ∧ ¬ (Once c.1 h ∧ Stands G c.1 h)

theorem side (G : Setting) (n : ℕ) (ι α : Type) (A : SideAdversary ι α) (hL : 2 ≤ G.length) :
    chance ((fun r => Bad G r.1.1 r.2) <$> sidePlay G n A) ≤
      ∑ i ∈ Finset.range n, (S G).euf (forger (S G) n i (sideRun G A)) + (S G).coll (sideFinder G n A) := by
  let xs (r : (Header × α) × Record ι) : List (Bytes × Bytes) := hd r.1.1 :: r.2.1.flatMap (·.1.inputs)
  let B (r : (Header × α) × Record ι) : Prop :=
    ¬ ∀ x ∈ xs r, ∀ y ∈ xs r, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y
  have inv := leaves_serve₂ (I := SideInv G n) (side_step G n) A ([], []) ([], [])
    ⟨(front G).inv_nil n, by simp⟩
  have h := union_bound (S G) n (sideRun G A) (fun r => Bad G r.1.1 r.2) B
    (leaves_mono inv fun r hr bad => by
      by_contra hn
      push Not at hn
      have apart : ∀ x ∈ xs r.1, ∀ y ∈ xs r.1, (S G).hash x.1 x.2 = (S G).hash y.1 y.2 → x = y := hn.2
      have hS := hr.1.sound
      have hC := clean_of_inv hr.1 hn.1
      have hA : Consensus.Apart G r.1.2.1 :=
        fun x hx y hy => apart x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      rcases bad with v | ⟨⟨a, early, ht, hc⟩, off⟩
      · exact v (views hS hC hA hL hr.2)
      obtain ⟨he, hh⟩ := hr.2 _ _ _ ht
      obtain ⟨h', e, htr, hm⟩ := trusted_of_held hh hc
      have hm' : hd h' ∈ hashed r.1.2.1 := by
        obtain ⟨x, hx, hi⟩ := List.mem_flatMap.1 hm
        exact List.mem_flatMap.2 ⟨x, he.subset hx, hi⟩
      have : h' = r.1.1.1 := Header.input_inj (congrArg Prod.snd
        (apart _ (List.mem_cons_of_mem _ hm') _ List.mem_cons_self e))
      subst this
      exact off ⟨⟨early, he, htr⟩, stands hS hC hA hL (Once.line hS hC hA hL ⟨early, he, htr⟩)⟩)
  have h2 := coll_ge (S G) (sidePlay G n A) xs
  have e1 : ∀ P : (Header × α) × Record ι → Prop, (ex (sidePlay G n A) fun a => ind (P a)) =
      ex ((sideRun G A).serve (store (S G) n) ([], [])) fun r => ind (P r.1) := fun P => ex_bind _ _ _
  rw [chance_map, e1]
  refine (real_of_le h (fun _ => wins_ne_top _ _) (ex_ind_ne_top _ _)).trans (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => (euf_eq _ _).ge
  · rw [← e1 B]
    exact h2

theorem client_holds : Client := by
  intro τ O RO TS M E C G n sg J late level hL hg
  have side := side G n _ _ (around TS M sg E C J) hL
  rw [chance_map, ← event_eq TS M G n sg E C J fun h c => ind (Bad G h c)] at side
  refine le_trans ?_ (add_le_add le_rfl side)
  have goal : (if late then M.unanswered level else M.unapproved level) =
      M.forged level fun w => M.New w (took TS late w) late level := by cases late <;> rfl
  unfold Model.adv Model.game
  rw [goal, show groupForger TS G n sg J = fun x => (·.1.1) <$> embed TS G n sg J x from rfl, play_map, pr_eq, pr_eq]
  have fin : ∀ (g : E.σ → ℝ≥0∞), (∀ s, g s ≤ 1) → ∑' s, E.start s * g s ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (hg s)).trans E.start.tsum_coe.le)
  have t1 := fun (p : Prog O RO Prop) => fin (fun s => ex (p.serve (envHost E) s) fun r => ind r.1)
    fun _ => ex_le_const fun _ => ind_le_one _
  have t2 := fin (fun s => ex ((M.play C (embed TS G n sg J)).serve (envHost E) s)
    fun r => ind (Bad G r.1.1.1.2 r.1.1.2)) fun _ => ex_le_const fun _ => ind_le_one _
  rw [← ENNReal.toReal_add (t1 _) t2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1 _, t2⟩) ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [← mul_add]
  gcongr
  simp only [bind_eq, map_eq, bind_assoc', ret_bind, serve_bind, ex_bind]
  rw [← ex_add]
  refine ex_le_of_leaves (leaves_served (joint_leaves TS M G n sg late hg C J) _ s) ?_
  rintro ⟨⟨⟨⟨f, h⟩, log, tests⟩, g⟩, s'⟩ all
  simp only [wrong, Model.forged, bind_eq, pure_eq, serve_bind, serve_ret, ex_bind, ex_ret]
  rw [← ex_const ((M.valid g.log level f).serve (envHost E) s') (ind (Bad G h (log, tests))), ← ex_add]
  refine ex_mono _ fun ok => ?_
  by_cases hw : ¬ Views G log tests ∨ ok.1 ∧ sg.names f.msg = some (digest (S G) h) ∧
      M.New g.log (Misled TS G sg late tests g.log) late level f ∧ ¬ (Once log h ∧ Stands G log h)
  swap
  · exact (ind_false hw).le.trans zero_le
  refine (ind_le_one _).trans ?_
  rcases hw with v | hw
  · exact le_add_left (ind_true (Or.inl v)).ge
  by_cases new : M.New g.log (took TS late g.log) late level f
  · exact le_add_right (ind_true ⟨hw.1, new⟩).ge
  · exact le_add_left (ind_true (Or.inr ⟨tested_of_excused TS M G sg all hw.2.1 hw.2.2.1 new, hw.2.2.2⟩)).ge

end Consensus.Frazil
