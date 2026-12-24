import MoulinMajority.Sealed.Identify.Proof.LabelTop
/-! # Refusals in the log give batches with labels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
variable {L : Split.Trace G}
theorem noDraw_takes (τ) (e : Outcome G) : NoDraw (e.takes τ) := by
  cases e with
  | load => trivial
  | phase => exact Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => Hop.noDraw_bind (noDraw_answered _) fun _ => trivial
theorem refuses_eq (q : Party G → Desk G V) (msg p part ts m got) : Outcome.refuses q msg (.phase t c p part ts m got) = (firstLive q t c).elim (pure False) fun τ =>
    (fun ok => m = msg ∧ τ ∈ ts ∧ ¬ ok) <$> Outcome.takes τ (.phase t c p part ts m got) := rfl
theorem spurns_eq (q : Party G → Desk G V) (msg p part ts m got) : Outcome.spurns q msg (.phase t c p part ts m got) = (firstLive q t c).elim (pure False) fun τ =>
    refuseCode t p.key (whole q t c) (imageBy t (wordAt q t c) (toldAt q t c) τ) τ msg := rfl
theorem noDraw_refuses (q : Party G → Desk G V) (msg) (e : Outcome G) : NoDraw (e.refuses q msg) := by
  cases e with
  | load => trivial
  | phase => rw [refuses_eq]; exact noDraw_elim _ fun τ => Hop.noDraw_map _ (noDraw_takes τ _)
section
attribute [local irreducible] NoDraw
theorem noDraw_refuseCode (key x W τ msg) : NoDraw (refuseCode t key x W τ msg) := by
  rw [refuseCode]
  refine Hop.noDraw_bind (Hop.noDraw_call _) fun A => Hop.noDraw_bind (noDraw_code (.spend key A msg)) fun mu => ?_
  refine Hop.noDraw_bind (noDraw_steer' (fun _ => Hop.noDraw_call _) _ A mu (some _)) fun _ => ?_
  split
  exacts [noDraw_ret _, noDraw_ret _]
theorem noDraw_spurns (q : Party G → Desk G V) (msg) (e : Outcome G) : NoDraw (e.spurns q msg) := by
  cases e with
  | load => exact noDraw_ret _
  | phase => rw [spurns_eq]; exact noDraw_elim _ fun τ => noDraw_refuseCode _ _ _ τ msg
end
theorem refuse_of {g : Oracles} {p : ReadyBatch} {part : ℕ → Moulin.Proof.Both Common.Fq} {ts msg τ} {x : OutputShares} {W : Mat → Vec 6 Common.Fq} (lt : τ < 32) (mem : τ ∈ ts)
    (im : p.image τ = some (W (g (.a p.key.rho))))
    (no : ¬ eval g (Outcome.takes τ (.phase t c p part ts msg (eval g (trueLists t.afterCommit p ts msg x))))) : eval g (refuseCode t p.key x W τ msg) := by
  have ea (y : Ask) : eval g (answered y) = y.at g := by cases y <;> rfl
  rw [show trueLists t.afterCommit p ts msg x = trueLists t { p with A := g (.a p.key.rho) } ts msg x by
      rcases t with _ | ⟨S, key, K, _ | k, s⟩ | _ <;> rfl,
    eval_trueLists _ _ _ _ rfl, tildes_eq, Outcome.takes, eval_bind, Hop.eval_call, eval_bind, ea] at no
  dsimp only at no
  rw [eval_bind, ea, show ∀ (a b d : Vals) l, ([a, b, d] ++ l).getD 1 0 = b from fun _ _ _ _ => rfl, eval_pure] at no
  set A := g (.a p.key.rho)
  set y := both (fun k => (x (.nonce τ) k).2) + ((0, W A) : Moulin.Proof.Both Common.Fq) with hy
  have hw : ((ts.idxOf? τ).map fun n => enc' 14 fun k => (cut (0, 1536 * ts.length) (signW A ts x) (1536 * n + k)).2 + (p.image τ).getD 0 k) =
      some (enc' 14 (A.app y.1 + y.2)) := by
    rw [(idxOf?_get mem).1, Option.map_some, im]
    refine congrArg some (congrArg (enc' 14) (funext fun i => ?_))
    have lt : 1536 * ts.idxOf τ + i.val < 1536 * ts.length := by
      have := List.idxOf_lt_length_of_mem mem; have := i.2; nlinarith
    simp only [cut, if_pos lt, signW, ofQ, byTry_at _ (idxOf?_get mem).2 (show i.val < 1536 from i.2), nth_fin, imageOf, hy, Prod.fst_add, Prod.snd_add,
      add_zero, Pi.add_apply, Option.getD_some]
    ring
  generalize hp : Ask.at g (.offsets ..) = pk at no
  have at' : pk τ = eval g (pickOffset t.row hash A (eval g (digest hash (p.key.pk A) msg)) (enc' 14 (A.app y.1 + y.2))) := by
    rw [← hp, Ask.at, Ask.code, eval_map, eval_each, dif_pos lt]
    dsimp only
    rw [hw]; rfl
  rw [refuseCode, eval_bind, Hop.eval_call, eval_bind]
  dsimp only
  rw [eval_bind, ← at']
  rcases e : pk τ with _ | z
  · trivial
  dsimp only
  rw [eval_pure]
  exact fun acc => no (taken_of mem e acc)
section
attribute [local irreducible] Hop.eval
theorem spurn_of (hG : G.Ok) {msg} {x : Label G} (px : Placed w z L x) (rt : Right w z x.1) (miss : eval (ora w) (x.1.refuses (fun i => (z.1.state i).2) msg)) :
    Least (fun i => (z.1.state i).2) x.1 ∧ (∃ y ∈ L, y.1.h.no = x.2.1 ∧ y.1.h.rid = x.2.2.1 ∧ y.2 = x.2.2.2) ∧ eval (ora w) (x.1.spurns (fun i => (z.1.state i).2) msg) ∧
      x.1.Marks w.pub.1 (fun i => (z.1.state i).2) (taskOf x.1) x.2.2.1 x.2.2.2 := by
  obtain ⟨e, no, rid, salt⟩ := x
  cases e; · exact (Eq.mp (eval_pure _ False) miss).elim
  rename_i t c p part ts m got
  obtain ⟨o, own, ⟨rfl, -⟩, -⟩ := rt
  obtain ⟨⟨S, K, ht⟩, ok, kept, shot, sub, κ, th, r, o', ⟨-, im⟩, -, all⟩ := px
  obtain ⟨st, told, -, wd⟩ := stands_of hG ht ok kept fun j hj => (all j hj).2
  dsimp only at miss ⊢
  rw [refuses_eq] at miss
  rw [spurns_eq]
  rcases e : firstLive (fun i => (z.1.state i).2) t c with _ | τ
  · rw [e] at miss; exact (Eq.mp (eval_pure _ False) miss).elim
  rw [e, Option.elim_some, eval_map] at miss
  obtain ⟨rfl, mem, no⟩ := miss
  refine ⟨⟨τ, mem, e⟩, shot, ?_, rfl, ⟨S, K, ht⟩, st, fun j hj a ha => ?_⟩
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (sub τ mem)
    rw [Option.elim_some, told, wd, own.whole]
    exact refuse_of (List.mem_range.1 (List.mem_of_find?_eq_some e)) mem (hy.trans (congrArg some (im τ y hy))) no
  · obtain ⟨-, a', ha', near, -⟩ := all j hj
    cases (show proc z j (c j) = some a from ha).symm.trans ha'
    exact ⟨near.2.1, near.2.2.2.1⟩
end
theorem spurns_of (hG : G.Ok) (b : Base w z) (bud : Budget z.1.log) {n log msg k} {s : Salts n} (salts : ∀ x ∈ L, x.2 = s.at x.1.h.no x.1.h.rid)
    (rt : ∀ e ∈ log, Right w z e) (u : Seated w z L n log) (many : k ≤ log.countP fun e => decide (eval (ora w) (e.refuses (fun i => (z.1.state i).2) msg))) :
    ((L.map fun x => (x.1.h.no, x.1.h.rid)).map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (v : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (v i, rid i)) I ∧
      ∀ i ∈ I, (i, rid i) ∈ L.map (fun x => (x.1.h.no, x.1.h.rid)) ∧ ∃ e ∈ log, eval (ora w) (e.spurns (fun i => (z.1.state i).2) msg) ∧
        e.Marks w.pub.1 (fun i => (z.1.state i).2) (v i) (rid i) (s.at i (rid i)) := by
  obtain ⟨nos, -, l, rfl, all, pw, low⟩ := u
  refine ⟨by rw [List.map_map]; exact (show L.map _ = _ from nos) ▸ List.nodup_reverse.2 List.nodup_range, ?_⟩
  set l' := l.filter fun x => decide (eval (ora w) (x.1.refuses (fun i => (z.1.state i).2) msg))
  have hit (x) (hx : x ∈ l') := spurn_of hG (all x (List.mem_filter.1 hx).1) (rt _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)) (of_decide_eq_true (List.mem_filter.1 hx).2)
  have pw' : l'.Pairwise fun x y => x.2.1 ≠ y.2.1 ∧ (taskOf x.1, x.2.2.1) ≠ (taskOf y.1, y.2.2.1) :=
    (pw.filter _).imp_of_mem fun hx hy u => parted hG b bud u (all _ (List.mem_filter.1 hx).1) (all _ (List.mem_filter.1 hy).1) (hit _ hx).1 (hit _ hy).1
  have nd : (l'.map (·.2.1)).Nodup := List.pairwise_map.2 (pw'.imp (·.1))
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq (s := (l'.map (·.2.1)).toFinset) (n := k) (by
    rw [List.toFinset_card_of_nodup nd, List.length_map, ← List.countP_eq_length_filter]
    rwa [List.countP_map] at many)
  have one (i) (hi : i ∈ I) : ∃ x ∈ l', x.2.1 = i := by simpa using sub hi
  have : Nonempty (Label G) := ⟨(.load (.keygen 0) 0 ⟨0, 0, 0, 0, 0⟩ none, 0, 0, 0)⟩
  choose! x mx ex using one
  refine ⟨I, mem_powersetCard.2 ⟨fun i hi => mem_range.2 ?_, card⟩, fun i => taskOf (x i).1, fun i => (x i).2.2.1, fun i hi i' hi' e => by_contra fun ne => ?_, fun i hi => ?_⟩
  · have := low _ (List.mem_filter.1 (mx i hi)).1 (by have := (hit _ (mx i hi)).1; revert this; cases (x i).1; exacts [id, fun _ => trivial])
    have := ex i hi
    omega
  · exact (pairwise_ne (fun _ _ u => ⟨u.1.symm, u.2.symm⟩) pw' _ (mx i hi) _ (mx i' hi') fun v => ne (by rw [← ex i hi, v, ex i' hi'])).2 e
  · obtain ⟨-, ⟨y, my, e₁, e₂, e₃⟩, fails, tags⟩ := hit _ (mx i hi)
    refine ⟨List.mem_map.2 ⟨y, my, by rw [e₁, e₂, ex i hi]⟩, _, List.mem_map_of_mem (List.mem_filter.1 (mx i hi)).1, fails, ?_⟩
    rwa [← e₃, salts y my, e₁, e₂, ex i hi] at tags
theorem spurns : Spurns := fun G V D dec B n s msg k _ _ hG reads gr hv hM =>
  split_goal hG (fun y => y.1.2) gr hv hM (tally_salted B n s) _ _
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (noDraw_refuses _ _) _) fun _ _ => trivial))
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (fun e => Hop.noDraw_map _ (noDraw_spurns _ _ e)) _) fun _ _ => trivial)) fun o y m win => by
    obtain ⟨w, tr, L, rfl, b, asked, salts, u⟩ := ends_salted hG reads B n s o y m
    refine u.imp_right fun u => ?_
    rw [refusals, eval_map, eval_via, Seen.eval_mapM, List.countP_map] at win
    obtain ⟨nd, I, mI, v, rid, inj, all⟩ := spurns_of (z := (y.2, tr)) hG b win.2 salts u.1 u.2 win.1
    rw [spurned, eval_map, eval_via, Seen.eval_mapM, asked, show y.2.log.pub = w.pub from b.pub]
    refine ⟨win.2, nd, I, mI, v, rid, inj, fun i hi => ⟨(all i hi).1, ?_⟩⟩
    obtain ⟨e, he, fails, tags⟩ := (all i hi).2
    exact ⟨_, List.mem_map_of_mem he, by rw [eval_map]; exact ⟨fails, tags⟩⟩
end MoulinMajority.Sealed.Identify.Sure
