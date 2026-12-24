import MoulinHelped.Proof.Fast.CallGateOnward
import MoulinHelped.Proof.Fast.CallLateStage
open Common MoulinHelped.ByteBlame MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.Fast.CallGate
open Classical Finset Shared.Games MoulinHelped.ByteBlame MoulinHelped.Linking.Keep
variable {G : Setup} {k : Kit G} {l u : Link G} {S : Finset (Party G)} {w said : Party G → Option Bytes} {fits : Party G → Bytes → Prop}
  {opens : Bool} {m : ByteBlame.CoordRuns G}

theorem among_true (ok : k.Ok) (sub : ∀ {j}, j ∈ u.task.parties → j ∈ l.task.parties) (num : u.task.number = l.task.number) (b : Road.Batch l.task)
    (ov : Road.Over l.task S) (h : Road.Heard u.task opens w said m)
    (hs : ∀ j ∈ u.task.parties \ G.corrupt, (said j = none ∧ j ∈ m.2) ∨ Road.Blames l.task j (said j) S ∨ ∃ d, said j = some d ∧ d.length ≠ 1 ∧ fits j d) :
    Road.Right l.task (ByteBlame.sortMessages u w fits (S.sort (· ≤ ·))) m S := by
  have up {j} (hj : j ∈ u.task.partyList) : j ∈ S.sort (· ≤ ·) := (mem_sort _).2 (ov.1 (sub (mem_olds.1 hj)))
  refine ⟨fun j hj => ?_, fun e he => ?_, ⟨(sort_nodup ..).filter _, fun j hj => ?_⟩, nofun⟩
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    obtain ⟨d, hd, u1, u2⟩ := of_decide_eq_true u
    refine ⟨up hj, by_contra fun n => ?_⟩
    rcases (h j (mem_olds.1 hj)).1 with u | u | u
    · rw [u.1] at hd; cases hd
    · exact n u
    have hd' : said j = some d := u.symm.trans hd
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n⟩) with v | ⟨i, m1, e⟩ | ⟨d', e, -, v⟩
    · rw [v.1] at hd'; cases hd'
    · have m2 := mem_erase.1 (mem_inter.1 m1).1
      refine List.find?_eq_none.1 u1 i ((List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨m2.1, (mem_sort _).2 m2.2⟩) ?_
      rw [num]; simpa using Option.some.inj (hd'.symm.trans e)
    · cases hd'.symm.trans e; exact u2 v
  · obtain ⟨j, hj, he⟩ := List.mem_filterMap.1 he
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨d, hd, hi⟩ := Option.bind_eq_some_iff.1 hi
    obtain ⟨a1, a2, a3⟩ := Road.blamed_spec hi
    rw [num] at a3
    refine ⟨card_pair a2.symm, (sort_toFinset S (· ≤ ·)).symm ▸ insert_subset (ov.1 (sub (mem_olds.1 hj))) (singleton_subset_iff.2 a1),
      fun n => ?_⟩
    rw [disjoint_insert_left, disjoint_singleton_left] at n
    rcases (h j (mem_olds.1 hj)).1 with v | v | v
    · rw [v.1] at hd; cases hd
    · exact n.1 v
    have hd' : said j = some d := v.symm.trans hd
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n.1⟩) with v' | ⟨i', m1, e⟩ | ⟨d', e, len, -⟩
    · rw [v'.1] at hd'; cases hd'
    · obtain ⟨m1, m2⟩ := mem_inter.1 m1
      exact n.2 (Road.le_number ok b (ov.2 (mem_of_mem_erase m1)) (ov.2 a1) ((Option.some.inj (hd'.symm.trans e)).symm.trans a3) ▸ m2)
    · cases hd'.symm.trans e; rw [Road.blamed_long len] at hi; cases hi
  · obtain ⟨hj, u⟩ := List.mem_filter.1 hj
    have u := of_decide_eq_true u
    refine ⟨up hj, by_contra fun n => ?_⟩
    rw [mem_union, not_or] at n
    rcases (h j (mem_olds.1 hj)).1 with v | v | v
    · exact n.2 v.2
    · exact n.1 v
    rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n.1⟩) with v' | ⟨i, -, e⟩ | ⟨d', e, -⟩
    · exact n.2 v'.2
    all_goals rw [← v, u] at e; cases e
end MoulinHelped.Fast.CallGate

namespace MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Road.Help.CallWire
open MoulinHelped.Fast.CallWire (ShortAt keepersL keepersL_old keepersL_number replySums)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {g : Fix'} {z : St G} {m : CoordRuns G} {K : Party G → Party G → ℕ}

variable (k g) in
def Flown (lb : Link G) (K' : Party G → Party G → ℕ) (cb : Party G → ℕ) (o : Party G → OutputShares) (p₀ : ReadyBatch) (N : ℕ) (l : Link G)
    (K : Party G → Party G → ℕ) (new : Bool) (c : Party G → ℕ) (q : Party G → PostCommit G Unit) (m : CoordRuns G) (z : St G)
    (y : (Party G → Option Bytes) × (Party G → ℕ)) (m' : CoordRuns G) (z' : St G) : Prop :=
  Le m m' ∧ Good k g z' ∧ Grown g z z' ∧
    (∀ j ∈ lb.task.parties \ G.corrupt, j ∉ lb.task.signers → cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z') ∧
    ∃ said, Heard (keepersL l).task new y.1 said m' ∧ ∀ j ∈ l.task.signers \ G.corrupt, ((said j).isSome → (if new then y.2 else c) j ∈ m'.1) ∧
      ((said j = none ∧ j ∈ m'.2 ∧ (new = false → cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z')) ∨
        N ≤ (if new then y.2 else c) j ∧ WentShort g l K j ((if new then y.2 else c) j) (q j) (said j) z' ∧
        cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z')
theorem taken_t {l l' : Link G} (h : l.task = l'.task) (w : Party G → Option Bytes) (fits : Party G → Bytes → Prop) (S : List (Party G)) :
    sortMessages l w fits S = sortMessages l' w fits S := by
  unfold sortMessages complainedOf; rw [h]
variable (F : Facts) (ok : k.Ok) (law : Lawful g)
include F ok law
theorem brief_rule {lb : Link G} {K' : Party G → Party G → ℕ} {cb : Party G → ℕ} {o : Party G → OutputShares} {p₀ : ReadyBatch} {N : ℕ}
    {S : Finset (Party G)} (bt : Batch lb.task) (ov : Over lb.task S) (lenb : ∀ j ∈ lb.task.parties \ G.corrupt, cb j < N) (p : PostCommit G Unit) :
    ∀ {l : Link G} {v x new c q m z}, Good k g z → l.task = lb.task → l.fast = true → l.attempts ≠ 0 → 1 ≤ l.n → l.start ≤ l.n →
      Road.Help.CallWire.Staged (oras g) (l.n - l.start) p → Gives k g (gather (keepersL l) v new x) m z (Flown k g lb K' cb o p₀ N l K new c q m z) →
      CallFlow.AlongStep l.task (oras g) p q → (new = false ∨ ∃ s k, p.run (oras g) = .send s k) →
      Gives k g (fastSession (S.sort (· ≤ ·)) p l v x new c) m z fun y m' z' => Le m m' ∧ Good k g z' ∧ Grown g z z' ∧
        (∀ f ∈ y, Right lb.task f m' S) ∧ (y = none → ∀ j ∈ lb.task.parties \ G.corrupt, cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z') := by
  induction p with
  | ask y f ih =>
    intro l v x new c q m z hz ht hs tr big st stage door along first
    rw [fastSession]
    refine (yields_oracles F ok law hz (noDraw_serve' ..)).then ?_
    rw [eval_serve]
    exact ih _ hz ht hs tr big st stage door along first
  | send s f ih =>
    intro l v x new c q m z hz ht hs tr big st stage door along first
    have bl : Batch l.task := ht ▸ bt
    have ovl : Over l.task S := ht ▸ ov
    have u₁ := liveOf_like l s
    obtain ⟨k', hq, along'⟩ := along
    obtain ⟨st3, stage'⟩ := stage
    have kt : (keepersL (liveOf l s)).task = (keepersL l).task := by simp only [keepersL, u₁.t]
    have hk {j} (hj : j ∈ (keepersL l).task.parties \ G.corrupt) : j ∈ l.task.signers \ G.corrupt :=
      mem_sdiff.2 ⟨(keepersL_old bl).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
    have hk' {j} (hj : j ∈ l.task.signers \ G.corrupt) : j ∈ (keepersL l).task.parties \ G.corrupt :=
      mem_sdiff.2 ⟨(keepersL_old bl).2 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
    rw [brief_fly, gather_t kt]
    simp only [taken_t kt]
    refine Gives.bind (door.mono fun wa m' z' ⟨le, g', gr, holdH, said, hd, went⟩ => ?_)
    have hs' (j) (hj : j ∈ (keepersL l).task.parties \ G.corrupt) : (said j = none ∧ j ∈ m'.2) ∨ Blames l.task j (said j) S ∨
        ∃ d, said j = some d ∧ d.length ≠ 1 ∧ (parts (liveOf l s) j d).isSome := by
      rcases (went j (hk hj)).2 with h | ⟨-, ⟨l', e, x', h1, h2, h3, h4⟩, -⟩
      · exact .inl ⟨h.1, h.2.1⟩
      obtain ⟨f', e1, e2, -⟩ := hq j (hk hj)
      rw [e1] at h3
      obtain ⟨a, -, -, -, ⟨v₀, rfl, -⟩, -⟩ := h3
      obtain ⟨-, p, wr, e''⟩ := h2
      have fe : l'.fields = (liveOf l s).fields := Help.CallWire.short_fields (l := { liveOf l s with digest := l'.digest })
        (Like.trans (l' := { l with digest := l'.digest }) ⟨u₁.t.symm, u₁.parts.symm, u₁.rid.symm, rfl, u₁.nu.symm, u₁.audited.symm, u₁.n.symm, u₁.start.symm, u₁.tries.symm, u₁.short.symm⟩ h1.like)
        (by rw [h4 f' _ e1, liveOf_live]; simp only [liveAt, e2]) (u₁.short.trans hs)
      obtain ⟨pa, len⟩ := F.parses G g _ (liveOf l s) l' _ p ok.1 (u₁.t.symm ▸ bl) (h1.like.t.trans u₁.t.symm)
        (h1.like.n.trans u₁.n.symm) fe (by rw [h1.seat, u₁.t]; exact l.task.keepers_old (mem_sdiff.1 (hk hj)).1) wr
      exact .inr (.inr ⟨_, e'', len, by rw [← h1.seat, pa]; rfl⟩)
    have R := CallGate.among_true (u := keepersL l) (fits := fun j d => (parts (liveOf l s) j d).isSome) ok
      (fun hj => l.task.keepers_old ((keepersL_old bl).1 hj)) (keepersL_number bl) bl ovl hd hs'
    split
    next hy => exact Gives.pure ⟨le, g', gr, fun fd hf => by cases hf; rw [← ht]; exact R, nofun⟩
    next hy =>
    have gone (j) (hj : j ∈ l.task.signers \ G.corrupt) : N ≤ (if new then wa.2 else c) j ∧
        WentShort g l K j ((if new then wa.2 else c) j) (q j) (said j) z' ∧ (if new then wa.2 else c) j ∈ m'.1 ∧
        cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z' := by
      obtain ⟨-, ne, -⟩ := taken_honest hd hy (hk' hj)
      rcases (went j hj).2 with h | h
      · exact absurd h.1 ne
      · exact ⟨h.1, h.2.1, (went j hj).1 (Option.isSome_iff_ne_none.2 ne), h.2.2⟩
    have hold (j) (hj : j ∈ lb.task.parties \ G.corrupt) : cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z' := by
      by_cases hkj : j ∈ lb.task.signers
      · exact (gone j (mem_sdiff.2 ⟨ht ▸ hkj, (mem_sdiff.1 hj).2⟩)).2.2.2
      · exact holdH j hj hkj
    split
    next hsh => exact Gives.pure ⟨le, g', gr, nofun, fun _ => hold⟩
    next hsh =>
    have nsh : ¬ (match s.step with | .release _ => true | _ => false) = true := by
      revert hsh; generalize s.step = st; cases st <;> intro h
      all_goals first | exact (h _ rfl).elim | exact Bool.false_ne_true
    have n3 : l.n < l.start + 3 := by have := st3 nsh; omega
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    obtain ⟨g₁, gr₁, sp₁⟩ := free_frame F ok law g' hf
    have went₁ (j) (hj : j ∈ l.task.signers \ G.corrupt) : (if new then wa.2 else c) j ∈ m'.1 ∧
        ∃ w, WentShort g l K j ((if new then wa.2 else c) j) (q j) w z₁ :=
      ⟨(gone j hj).2.2.1, _, wentShort_keeps _ _ g' gr₁ (fun e he => sp₁ e (List.mem_singleton.1 he ▸ (gone j hj).2.2.1)) (gone j hj).2.1⟩
    have hold₁ (j) (hj : j ∈ lb.task.parties \ G.corrupt) : cb j ∈ m'.1 ∧ Primed lb K' j (o j) (cb j) p₀ z₁ :=
      ⟨(hold j hj).1, primed_keeps _ _ g' gr₁ (fun e he => sp₁ e (List.mem_singleton.1 he ▸ (hold j hj).1)) (hold j hj).2⟩
    have apart (j) (hj : j ∈ l.task.signers \ G.corrupt) (j') (hj' : j' ∈ l.task.signers \ G.corrupt) (ne : j' ≠ j) :
        (if new then wa.2 else c) j' ≠ (if new then wa.2 else c) j := fun e => by
      obtain ⟨L, hL, sL⟩ := (gone j hj).2.1.link
      obtain ⟨L', hL', sL'⟩ := (gone j' hj').2.1.link
      rw [e, hL] at hL'
      cases hL'
      exact ne (sL'.symm.trans sL)
    have sep (j) (hj : j ∈ l.task.signers \ G.corrupt) (j') (hj' : j' ∈ lb.task.parties \ G.corrupt) : (if new then wa.2 else c) j ≠ cb j' := by
      have := (gone j hj).1; have := lenb j' hj'; omega
    refine (taking_yields F ok law g₁ (l := liveOf l s) (u₁.t.symm ▸ bl) _).then ?_
    let v' : View G := { common := replySums (liveOf l s) a.sum }
    let l' := next g (liveOf l s) (cutOf (liveOf l s) v') v'.common
    have tr' : l'.attempts ≠ 0 := u₁.tries ▸ tr
    have big' : 1 ≤ l'.n := Nat.succ_pos _
    have st' : l'.start ≤ l'.n := by show (liveOf l s).start ≤ (liveOf l s).n + 1; rw [u₁.start, u₁.n]; omega
    have stage'' : Road.Help.CallWire.Staged (oras g) (l'.n - l'.start) (f (heardAs g (liveOf l s) (cutOf (liveOf l s) v') v'.common noWires) 0) := by
      show Road.Help.CallWire.Staged _ ((liveOf l s).n + 1 - (liveOf l s).start) _
      rw [u₁.n, u₁.start, show l.n + 1 - l.start = l.n - l.start + 1 by omega]
      exact stage' _
    have al : CallFlow.AlongStep l'.task (oras g) (f (heardAs g (liveOf l s) (cutOf (liveOf l s) v') v'.common noWires) 0)
        (fun j => k' j (heardAs g (liveOf l s) (cutOf (liveOf l s) v') v'.common noWires) 0) := by
      have e : l'.task = l.task := u₁.t
      rw [e]; exact along' _
    refine (ih _ 0 (l := l') g₁ (u₁.t.trans ht) (u₁.short.trans hs) tr' big' st' stage'' ?_ al (.inl rfl)).mono
      fun y m'' z'' h => ⟨le.trans h.1, h.2.1, gr.trans (gr₁.trans h.2.2.1), h.2.2.2⟩
    refine (Gate.Help.CallGate.door_onward F ok law g₁ (K := K) a.sum bl hs tr n3 big u₁.t hq went₁ apart hold₁ sep).mono
      fun y m'' z'' ⟨le', g'', gr'', hold', said', hd', went'⟩ => ⟨le', g'', gr'', fun j hj _ => ⟨le'.1 (hold j hj).1, hold' j hj⟩, said', hd',
        fun j hj => have hj' : j ∈ l.task.signers \ G.corrupt := (show l'.task = l.task from u₁.t) ▸ hj
          have hjo : j ∈ lb.task.parties \ G.corrupt := mem_sdiff.2 ⟨ht ▸ l.task.keepers_old (mem_sdiff.1 hj').1, (mem_sdiff.1 hj').2⟩
          ⟨fun _ => le'.1 (gone j hj').2.2.1, (went' j hj').elim (fun u => .inl ⟨u.1, u.2.1, fun _ => ⟨le'.1 (hold j hjo).1, hold' j hjo⟩⟩)
            fun u => .inr ⟨(gone j hj').1, u, le'.1 (hold j hjo).1, hold' j hjo⟩⟩⟩
  | done b =>
    rintro l v x new c q m z hz ht hs tr big st stage door along (rfl | ⟨s, f, e⟩)
    swap; · cases e
    have bl : Batch l.task := ht ▸ bt
    have ovl : Over l.task S := ht ▸ ov
    rw [fastSession] <;> try (intro _ _ h; cases h)
    refine Gives.bind (door.mono fun y m' z' ⟨le, g', gr, holdH, said, hd, went⟩ => Gives.pure ⟨le, g', gr, fun fd hf => ?_, fun _ j hj => ?_⟩)
    rotate_left
    · by_cases hkj : j ∈ lb.task.signers
      · rcases (went j (mem_sdiff.2 ⟨ht ▸ hkj, (mem_sdiff.1 hj).2⟩)).2 with h | h
        · exact h.2.2 rfl
        · exact h.2.2
      · exact holdH j hj hkj
    split_ifs at hf with hp
    swap; · cases hf
    cases hf
    have R := CallGate.among_true (u := keepersL l) (fits := fun _ _ => True) ok (fun hj => l.task.keepers_old ((keepersL_old bl).1 hj))
      (keepersL_number bl) bl ovl hd fun j hj => ?_
    · rw [← ht]; exact ⟨nofun, R.2.1, ⟨List.nodup_nil, nofun⟩, nofun⟩
    have hj' : j ∈ l.task.signers \ G.corrupt := mem_sdiff.2 ⟨(keepersL_old bl).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
    rcases (went j hj').2 with h | ⟨-, ⟨l', e, x', h1, h2, h3, -⟩, -⟩
    · exact .inl ⟨h.1, h.2.1⟩
    obtain ⟨a, -, -, -, hx⟩ := h3
    have stop := along j hj'
    revert hx stop; generalize (q j).run (oras g) = P
    cases P <;> intro hx stop <;>
      first | exact absurd rfl (stop _ _) | (dsimp only at hx; subst hx; exact .inr (.inr ⟨[], h2.2, by simp, trivial⟩))
  | fail =>
    rintro l v x new c q m z hz ht hs tr big st stage door along (rfl | ⟨s, f, e⟩)
    swap; · cases e
    have bl : Batch l.task := ht ▸ bt
    have ovl : Over l.task S := ht ▸ ov
    rw [fastSession] <;> try (intro _ _ h; cases h)
    refine Gives.bind (door.mono fun y m' z' ⟨le, g', gr, holdH, said, hd, went⟩ => Gives.pure ⟨le, g', gr, fun fd hf => ?_, fun _ j hj => ?_⟩)
    rotate_left
    · by_cases hkj : j ∈ lb.task.signers
      · rcases (went j (mem_sdiff.2 ⟨ht ▸ hkj, (mem_sdiff.1 hj).2⟩)).2 with h | h
        · exact h.2.2 rfl
        · exact h.2.2
      · exact holdH j hj hkj
    split_ifs at hf with hp
    swap; · cases hf
    cases hf
    have R := CallGate.among_true (u := keepersL l) (fits := fun _ _ => True) ok (fun hj => l.task.keepers_old ((keepersL_old bl).1 hj))
      (keepersL_number bl) bl ovl hd fun j hj => ?_
    · rw [← ht]; exact ⟨nofun, R.2.1, ⟨List.nodup_nil, nofun⟩, nofun⟩
    have hj' : j ∈ l.task.signers \ G.corrupt := mem_sdiff.2 ⟨(keepersL_old bl).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
    rcases (went j hj').2 with h | ⟨-, ⟨l', e, x', h1, h2, h3, -⟩, -⟩
    · exact .inl ⟨h.1, h.2.1⟩
    obtain ⟨a, -, -, -, hx⟩ := h3
    have stop := along j hj'
    revert hx stop; generalize (q j).run (oras g) = P
    cases P <;> intro hx stop <;>
      first | exact absurd rfl (stop _ _) | (dsimp only at hx; subst hx; exact .inr (.inr ⟨[], h2.2, by simp, trivial⟩))
end MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
