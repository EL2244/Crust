import ExactSeeds.Shares.Proof.StepReplyDefs
/-! The invariant after a party has moved or closed a run. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

section Moved
variable {r r' : RunReq X.Γ.N} {w w₀ w' : List Reply} {live : Bool} {n' : ℕ} (mv : Moved st st₁ i n r w₀ w live)
include mv
theorem Moved.other (h : ¬ (j = i ∧ n' = n)) : (st₁.party j).runs[n']? = (st.party j).runs[n']? := by
  rw [mv.runs]; split_ifs with e
  · subst e; exact List.getElem?_set_ne fun k => h ⟨rfl, k.symm⟩
  · rfl
theorem Moved.new : (st₁.party i).runs[n]? = some ⟨r, true, w, live⟩ := by
  rw [mv.runs, if_pos rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 mv.old).1]
theorem Moved.length (j) : (st₁.party j).runs.length = (st.party j).runs.length := by
  rw [mv.runs]; split_ifs with e
  · subst e; exact List.length_set
  · rfl
theorem Moved.back {z} (h : z ∈ (st₁.party j).runs) : z ∈ (st.party j).runs ∨ (j = i ∧ z = ⟨r, true, w, live⟩) := by
  rw [mv.runs] at h; split_ifs at h with e
  · subst e; exact (List.mem_or_eq_of_mem_set h).imp_right fun k => ⟨rfl, k⟩
  · exact .inl h
theorem Moved.has : Has st₁ j r' ↔ Has st j r' := by
  refine ⟨fun ⟨z, h, e⟩ => ?_, fun h => h.mono mv.keeps⟩
  rcases mv.back h with h | ⟨rfl, rfl⟩
  · exact ⟨z, h, e⟩
  · exact ⟨_, List.mem_of_getElem? mv.old, e⟩
theorem Moved.hasSent (h : HasSent X.Γ st j r' w') : HasSent X.Γ st₁ j r' w' :=
  let ⟨_, hx, e⟩ := h; let ⟨x', h', k⟩ := mv.keeps.mem_runs hx; ⟨x', h', k.1.trans e.1, k.2.1 e.2.1, e.2.2.trans k.2.2.1⟩
/-- A view on which a party has now sent, and had not before, lies in the stretch that the move added. -/
theorem Moved.sent_back (h : HasSent X.Γ st₁ j r' w') (o : ¬ HasSent X.Γ st j r' w') : r' = r ∧ w' <+: w ∧ ¬ w' <+: w₀ := by
  obtain ⟨z, h, e⟩ := h
  rcases mv.back h with h | ⟨rfl, rfl⟩
  · exact (o ⟨z, h, e⟩).elim
  · exact ⟨e.1.symm, e.2.2, fun k => o ⟨_, List.mem_of_getElem? mv.old, e.1, rfl, k⟩⟩
end Moved

theorem Tied.moved {r w₀ w live} (t : Tied μ p st L x W) (mv : Moved p.st st₁' i n r w₀ w live) (z : Same st₁ st₁') (R) :
    Tied μ { p with m := { p.m with runs := R }, st := st₁' } st₁ L x W := by
  have V : X.vals μ { p.m with runs := R } st₁' = X.vals μ p.m p.st := by unfold vals; rw [mv.values]; rfl
  have O (u j) : X.own μ { p.m with runs := R } st₁' u j = X.own μ p.m p.st u j := by unfold own points; rw [mv.values]; rfl
  have go {b} (h : ExactSeeds.Proof.Going st₁' b) : ExactSeeds.Proof.Going p.st b := by
    unfold ExactSeeds.Proof.Going at h ⊢; rwa [mv.batches] at h
  refine ⟨z, ⟨fun y r g q => ?_, fun y P j g => ?_⟩, ?_, t.fair, t.sent, fun u j y h s => ?_, t.macs, t.macsNone, fun u a y h => ?_,
    t.blank, t.vault, fun n side h => t.errors n side (mv.errors ▸ h), fun u a side h s e l => ?_,
    fun u a side h s l => mv.keeps.seen (t.mark u a side h s l), fun r' v a g s h c => ?_, fun r' v a g D j s hj h => ?_⟩
  · change st₁'.values.parts y = _
    rw [mv.values]
    refine t.filled.parts y r (go g) ?_
    unfold ExactSeeds.Proof.reqOf at q ⊢; rwa [← mv.batches]
  · change ∃ l < 32, (st₁'.values.slot y P j).B = _
    rw [mv.values]; exact t.filled.hot y P j (go g)
  · change X.Safe p.m p.T (X.vals μ { p.m with runs := R } st₁')
    rw [V]; exact t.safe
  · change _ ∧ _ = X.own μ { p.m with runs := R } st₁' u j
    rw [O]; exact t.data u j y h s
  · change _ = (X.vals μ { p.m with runs := R } st₁').truth _ _ _
    rw [V]; exact t.record u a y h
  · exact let ⟨b, c⟩ := t.shift u a side h s e l; ⟨mv.keeps.errors b, mv.keeps.seen c⟩
  · change (_, _, _, Protocol.Val.residues (lowOf st₁'.values r' v a g)) ∈ st₁'.seen
    rw [mv.values]
    by_cases o : Sent X.Γ X.C p.st r' v
    · exact mv.keeps.seen (t.low r' v a g s o c)
    · obtain ⟨j, hj, hc, o⟩ : ∃ j ∈ r'.O, j ∉ X.C ∧ ¬ HasSent X.Γ p.st j r' v := by
        by_contra k; exact o fun j hj hc => by_contra fun l => k ⟨j, hj, hc, l⟩
      obtain ⟨rfl, b, c⟩ := mv.sent_back (h j hj hc) o
      exact mv.low v a g b c s h
  · change (_, _, _, Protocol.Val.residues fun k => if k ∈ D then ((st₁'.values.gate _ k : ℤ) : Fq) else 0) ∈ st₁'.seen
    rw [mv.values]
    by_cases o : HasSent X.Γ p.st j r' v
    · exact mv.keeps.seen (t.band r' v a g D j s hj o)
    · obtain ⟨rfl, b, c⟩ := mv.sent_back h o
      exact mv.band v a g D b c s

theorem Order.moved {r w₀ w live} (o : Order p none) (mv : Moved p.st st₁' i n r w₀ w live) {R : X.G.H → List (Option (Bool × X.G.Sight))}
    (other : ∀ j n', ¬ (j = i ∧ n' = n) → (R j)[n']? = (p.m.runs j)[n']?) (len : ∀ j, (R j).length = (p.m.runs j).length)
    (shut : (R i)[n]? = some none → live = false) (here : ∀ z, (R i)[n]? = some (some z) → ∃ v, pend = some (i, n, v))
    (pe : ∀ i' n' v, pend = some (i', n', v) → i' = i ∧ n' = n ∧ i ∉ X.C ∧ p.Leads v ∧ v.step X.t ≠ .stop ∧ ¬ p.said v.g i ∧
      p.Came i v ∧ p.Newest i v ∧ r = v.req ∧ w = v.view ∧ (live ↔ v.Goes X.t)) :
    Order { p with m := { p.m with runs := R }, st := st₁' } pend := by
  have away {j n' z} (h : (R j)[n']? = some (some z)) (k : ∀ v, pend ≠ some (j, n', v)) : ¬ (j = i ∧ n' = n) := by
    rintro ⟨rfl, rfl⟩
    exact let ⟨v, e⟩ := here z h; k v e
  refine ⟨mv.reach o.reach, ?_, fun b => ?_, fun b => ?_, fun h => ?_, ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩,
    fun j => ((len j).trans (o.length j)).trans (mv.length j).symm, fun j hj => ?_, fun j r h => o.named j r (mv.has.1 h),
    fun j n' h => ?_, fun j n' u h k => ?_, fun j n' u h k => ?_, fun i' n' v e => ?_, fun g j h => ?_, o.line, fun g j => ?_,
    fun j y h => ?_⟩
  · change p.m.reqs = st₁'.batches.map _
    rw [mv.batches]; exact o.reqs
  · change p.m.digest b ≠ none ↔ ∃ B, st₁'.batches[b]? = some B ∧ _
    rw [mv.batches]; exact o.going b
  · change p.m.passed b ↔ ∃ B, st₁'.batches[b]? = some B ∧ _
    rw [mv.batches]; exact o.passed b
  · change _ ∧ ∀ b, ¬ ∃ B, st₁'.batches[b]? = some B ∧ _
    rw [mv.batches]; exact o.known h
  · exact List.length_eq_zero_iff.1 ((len j).trans (congrArg List.length (o.corrupt j hj)))
  · by_cases e : j = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, mv.new, shut h⟩
    · exact mv.other e ▸ o.shut j n' (other j n' e ▸ h)
  · exact mv.other (away h k) ▸ o.waits j n' u (other j n' (away h k) ▸ h) nofun
  · exact mv.other (away h k) ▸ o.runs j n' u (other j n' (away h k) ▸ h) nofun
  · obtain ⟨rfl, rfl, a, b, c, d, e, f, rfl, rfl, g⟩ := pe i' n' v e
    refine ⟨a, ?_, b, c, d, e, f, live, mv.new, g⟩
    exact ((len i').trans (o.length i')).symm ▸ (List.getElem?_eq_some_iff.1 mv.old).1
  · exact let ⟨u, a, b, c, d, e⟩ := o.said g j h; ⟨u, a, b, c, mv.hasSent d, e⟩
  · exact (o.maced g j).trans (exists_congr fun r => and_congr_left' mv.has.symm)
  · exact let ⟨r, a, b⟩ := o.tokens j y (mv.tokens j y h); ⟨r, a, mv.keeps.started b⟩

theorem reply_round_le (h : ReflTransGen (X.Steps T) u v) : u.round ≤ v.round := by
  induction h with
  | refl => rfl
  | tail _ s ih => rw [follows_round s.follows]; omega
theorem reply_req_eq (h : X.Steps T u v) : v.req = u.req := after_req (.single h.follows)

theorem Inv.pending (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u)))
    (s : X.Steps T u v) (w : u.check X.t ≠ none → (pub ((m, st), L, T) ((m, x), (st', W), T)).Whole u) {live : Bool}
    (mv : Moved st' st₁' i n u.req u.view v.view live) (l : live ↔ v.Goes X.t) (q : v.step X.t ≠ .stop) (z : Same st₁ st₁') :
    Inv μ (some (i, n, v)) ((m, st₁), L, T) ((m, x), (st₁', W), T) := by
  obtain ⟨-, ld, -, sd, nw⟩ := I.order.runs i n u run nofun
  have lv := Leads.step ld s
  refine ⟨rfl, rfl, I.order.moved (R := m.runs) mv (fun _ _ _ => rfl) (fun _ => rfl) (fun h => ?_) (fun _ _ => ⟨v, rfl⟩) ?_,
    I.tied.moved mv z m.runs⟩
  · rw [run] at h; cases h
  · rintro _ _ _ ⟨⟩
    refine ⟨rfl, rfl, fun h => ?_, lv, q, fun h => ?_, fun u' lu s' => ?_, fun u' lu su e => ?_, (reply_req_eq s).symm, rfl, l⟩
    · have : m.runs i = [] := I.order.corrupt i h
      rw [this] at run; cases run
    · have := reply_round_le (nw v lv h (reply_req_eq s))
      rw [follows_round s.follows] at this; omega
    · obtain rfl := Leads.parent I.order.tidy lu ld s' s
      exact ⟨sd, w⟩
    · exact (nw u' lu su (e.trans (reply_req_eq s))).tail s
theorem Inv.shut (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u))) {w}
    (mv : Moved st' st₁' i n u.req u.view w false) (z : Same st₁ st₁') :
    Inv μ none ((m.put i n none, st₁), L, T) ((m.put i n none, x), (st₁', W), T) := by
  refine ⟨rfl, rfl, I.order.moved (R := (m.put i n none).runs) mv (fun j n' h => ?_) (fun j => ?_) (fun _ => rfl) (fun y h => ?_) nofun,
    I.tied.moved mv z (m.put i n none).runs⟩
  · change (update m.runs i _ j)[n']? = (m.runs j)[n']?
    by_cases e : j = i
    · subst e; rw [update_self]; exact List.getElem?_set_ne fun k => h ⟨rfl, k.symm⟩
    · rw [update_of_ne e]
  · change (update m.runs i _ j).length = (m.runs j).length
    by_cases e : j = i
    · subst e; rw [update_self]; exact List.length_set
    · rw [update_of_ne e]
  · change (update m.runs i _ i)[n]? = _ at h
    rw [update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1] at h; cases h
end ExactSeeds.Shares.Proof.Setup
