import ExactSeeds.SlotBatch.Witness.PlayedMadeDefs
import ExactSeeds.SlotBatch.Proof.Joined.GuessSim
/-! # What a party stores comes from a run that has passed -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run Live Sent put engine)
open SeedEngine.Proof.Honest (rh rh_eq)
open SeedEngine.Proof.Game (Tb)
open Proof.Guess (leaves_any leaves_pure leaves_map leaves_all leaves_seq leaves_mono advance_rid)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {m : S.Memory} {w : S.Worlds}
  {s s' : S.E.Real} {T : Tb S.E}
/-- The run has begun, under the name `rid`. -/
def Named (rid : S.E.Dg) : S.E.Run → Prop
  | .unused => False
  | .joining L | .live L => L.view.rid = rid
  | .passed r _ => r = rid
  | .stopped => True
/-- The run of the newest salt has not begun while the salt is there. -/
def Fresh (s : S.E.Real) : Prop := ∀ j n, s.runs j n ≠ .unused → n ≤ s.count j ∧ (s.salt j = none ∨ n < s.count j)
/-- What a call of the engine keeps. -/
structure Later (s s' : S.E.Real) : Prop where
  fresh : Fresh s'
  named : ∀ j n rid, Named rid (s.runs j n) → Named rid (s'.runs j n)
  passed : ∀ j n rid o, s.runs j n = .passed rid o → s'.runs j n = .passed rid o
theorem Later.same (f : Fresh s) (r : s'.runs = s.runs) (c : s'.count = s.count) (t : s'.salt = s.salt) : Later s s' :=
  ⟨fun j n h => by rw [c, t]; exact f j n (r ▸ h), fun _ _ _ h => r ▸ h, fun _ _ _ _ h => r ▸ h⟩
theorem Later.put (f : Fresh s) {i n b} (r : s'.runs = put s.runs i n b) (c : s'.count = s.count) (t : s'.salt = s.salt)
    (old : s.runs i n ≠ .unused) (open' : ∀ rid o, s.runs i n ≠ .passed rid o) (name : ∀ rid, Named rid (s.runs i n) → Named rid b) :
    Later s s' := by
  refine ⟨fun j k h => ?_, fun j k rid h => ?_, fun j k rid o h => ?_⟩ <;> by_cases e : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := e; rw [c, t]; exact f _ _ old
  · rw [c, t]; exact f j k (by rwa [r, put_other _ _ e] at h)
  · obtain ⟨rfl, rfl⟩ := e; rw [r, put_same]; exact name _ h
  · rwa [r, put_other _ _ e]
  · obtain ⟨rfl, rfl⟩ := e; exact absurd h (open' _ _)
  · rwa [r, put_other _ _ e]
theorem send_rid (L : S.E.Live) (t j y) : Leaves (fun o => o.2.view.rid = L.view.rid) (L.send S.X t j y) := by
  unfold Live.send
  dsimp only
  split
  · split <;> exact leaves_any fun _ => leaves_pure rfl
  · exact leaves_pure rfl
/-- The addresses in a result hold the name `rid`. -/
def Tagged (rid : S.E.Dg) (o : S.E.Result) : Prop := ∀ s x b a, o.held s x = some b → b.address = some a → a.1 = rid
theorem tagged (L : S.E.Live) (t j) : Tagged L.view.rid (L.result t j) := fun s x b a h e => by
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  rfl
theorem engine_later (f : Fresh s) (c : S.E.Call) : Leaves (fun y => Later s y.2 ∧
    ∀ j n rid o, y.2.runs j n = .passed rid o → s.runs j n = .passed rid o ∨ (∃ v, c = .verdict j n v) ∧ Tagged rid o) (engine S.X c s) := by
  have same {a : Call.Ans S.E c} {u : S.E.Real} (r : u.runs = s.runs) (c' : u.count = s.count) (t : u.salt = s.salt) :
      Later s u ∧ ∀ j n rid o, u.runs j n = .passed rid o → s.runs j n = .passed rid o ∨ (∃ v, c = .verdict j n v) ∧ Tagged rid o :=
    ⟨.same f r c' t, fun _ _ _ _ h => .inl (r ▸ h)⟩
  have one {u : S.E.Real} {i n b} (r : u.runs = put s.runs i n b) (nb : (∀ rid o, b ≠ .passed rid o) ∨ (∃ v, c = .verdict i n v) ∧
      ∀ rid o, b = .passed rid o → Tagged rid o) (j k rid o)
      (h : u.runs j k = .passed rid o) : s.runs j k = .passed rid o ∨ (∃ v, c = .verdict j k v) ∧ Tagged rid o := by
    by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e
      have b' : b = .passed rid o := (put_same ..).symm.trans (r ▸ h)
      exact .inr ((nb.resolve_left fun nb => nb _ _ b').imp_right fun k => k _ _ b')
    · exact .inl (by rwa [r, put_other _ _ e] at h)
  cases c with
  | hash z => exact leaves_map (leaves_all (fun a => same (a := a) rfl rfl rfl) _)
  | fix | store => exact leaves_pure (same (a := ()) rfl rfl rfl)
  | result | peek => exact leaves_pure (same (a := none) rfl rfl rfl)
  | draw i =>
    simp only [engine]
    split
    · refine leaves_map (leaves_all (fun g => ⟨⟨fun j n h => ?_, fun _ _ _ => id, fun _ _ _ _ => id⟩, fun _ _ _ _ => .inl⟩) _)
      have := f j n h
      by_cases e : j = i
      · subst e; simp only [update_self]; omega
      · simpa only [update_of_ne e] using this
    · exact leaves_pure (same (a := none) rfl rfl rfl)
  | start i x u =>
    simp only [engine]
    split
    · exact leaves_pure (same (a := none) rfl rfl rfl)
    · split
      · rename_i fits
        have free : s.runs i (s.count i) = .unused := by_contra fun h => by
          obtain e | e := (f _ _ h).2
          exacts [(Option.some_ne_none _) (fits.2.1.symm.trans e), e.false]
        refine leaves_any fun rid => leaves_pure ⟨⟨fun j n h => ?_, fun j n r h => ?_, fun j n r o h => ?_⟩, one rfl (.inl nofun)⟩ <;>
          by_cases e : j = i ∧ n = s.count i
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨le_rfl, .inl (update_self ..)⟩
        · have := f j n (by dsimp only at h; rwa [put_other _ _ e] at h)
          by_cases d : j = i
          · subst d; exact ⟨this.1, .inl (update_self ..)⟩
          · simpa only [update_of_ne d] using this
        · obtain ⟨rfl, rfl⟩ := e; rw [free] at h; exact h.elim
        · dsimp only; rwa [put_other _ _ e]
        · obtain ⟨rfl, rfl⟩ := e; rw [free] at h; cases h
        · dsimp only; rwa [put_other _ _ e]
      · exact leaves_pure (same (a := none) rfl rfl rfl)
  | join i n y entry =>
    simp only [engine]
    split
    · rename_i L e
      split
      · exact leaves_seq (leaves_mono (send_rid ..) fun o k => leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun)
          fun rid h => by rw [e] at h; exact k.trans h, one rfl (.inl nofun)⟩)
      · exact leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun) fun _ _ => trivial, one rfl (.inl nofun)⟩
    · exact leaves_pure (same (a := .stop) rfl rfl rfl)
  | reply i n y entry =>
    simp only [engine]
    split
    · rename_i L e
      have stop := And.intro (Later.put (s' := { s with runs := put s.runs i n .stopped }) f rfl rfl rfl (by rw [e]; nofun)
        (by rw [e]; nofun) fun _ _ => trivial) (one (u := { s with runs := put s.runs i n .stopped }) rfl (.inl nofun))
      split
      · refine leaves_seq (leaves_mono (advance_rid ..) fun o k => ?_)
        split
        · exact leaves_pure stop
        · exact leaves_seq (leaves_mono (send_rid ..) fun o k' => leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun)
            fun rid h => by rw [e] at h; exact k'.trans ((k _ rfl).trans h), one rfl (.inl nofun)⟩)
      · exact leaves_pure stop
    · exact leaves_pure (same (a := .stop) rfl rfl rfl)
  | aside i n x y =>
    simp only [engine]
    split
    · rename_i L e
      refine leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun) fun _ h => ?_, one rfl (.inl ?_)⟩
      · rw [e] at h; split_ifs; exacts [h, trivial]
      · split_ifs <;> nofun
    · exact leaves_pure (same (a := ()) rfl rfl rfl)
  | verdict i n y =>
    simp only [engine]
    split
    · rename_i L e
      split
      · exact leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun) fun _ h => by rw [e] at h; exact h,
          one rfl (.inr ⟨⟨_, rfl⟩, fun _ _ k => by cases k; exact tagged _ _ _⟩)⟩
      · exact leaves_pure ⟨.put f rfl rfl rfl (by rw [e]; nofun) (by rw [e]; nofun) fun _ _ => trivial, one rfl (.inl nofun)⟩
    · exact leaves_pure (same (a := ()) rfl rfl rfl)

/-- Memory and engine agree on salts and names, and each stored key comes from a pass. -/
structure Kept (m : S.Memory) (s : S.E.Real) : Prop where
  fresh : Fresh s
  salts : ∀ i, m.salts i = s.count (S.holder i)
  names : ∀ i, ∀ y ∈ m.runs i, Named y.2.1 (s.runs (S.holder i) y.1)
  keys : ∀ i kid pts, m.keys i kid = some pts → ∃ n o, s.runs (S.holder i) n = .passed kid.1 o ∧
    kid.2 = ((S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) ∧ pts = S.spread fun s x => (o.held s x).elim 0 (·.point)
theorem Kept.later (h : Kept m s) (l : Later s s') (c : s'.count = s.count) : Kept m s' :=
  ⟨l.fresh, fun i => c ▸ h.salts i, fun i y hy => l.named _ _ _ (h.names i y hy), fun i kid pts e =>
    let ⟨n, o, a, b⟩ := h.keys i kid pts e; ⟨n, o, l.passed _ _ _ _ a, b⟩⟩
theorem Kept.shut (h : Kept m s) (i : G.H) (b : ℕ) :
    Kept { m with runs := update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) } s := by
  refine ⟨h.fresh, h.salts, fun l y hy => ?_, h.keys⟩
  by_cases e : l = i
  · subst e
    simp only [update_self] at hy
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_modify] at hk
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hk
    have := h.names l z (List.mem_of_getElem? hz)
    split_ifs <;> exact this
  · exact h.names l y (by simpa only [update_of_ne e] using hy)
theorem counts_kept (c : S.E.Call) (h : ∀ j, c ≠ .draw j) : Leaves (fun y => y.2.count = s.count) (engine S.X c s) := by
  cases c <;> simp only [engine] <;> try exact absurd rfl (h _)
  all_goals repeat' first | exact leaves_pure rfl | exact leaves_map (leaves_all (fun _ => rfl) _) | split | refine leaves_any fun _ => ?_
theorem kept_call (h : Kept m s) {c : S.E.Call} {r} (hr : r ∈ (lawWith (rh S.X) (call c) (s, T)).support)
    (n : ∀ j, c ≠ .draw j := by intro _ h; cases h) : Kept m r.2.1 := by
  rw [lawWith_call] at hr
  exact h.later (of_leaves (engine_later h.fresh c) hr).1 (of_leaves (counts_kept c n) hr)
theorem kept_step (x : S.Calls) (u : (S.Memory × S.Worlds) × S.E.Real × Tb S.E) (h : Kept u.1.1 u.2.1) :
    ∀ r ∈ (parties H C x u).support, Kept r.2.1.1 r.2.2.1 := by
  obtain ⟨⟨m, w⟩, s, T⟩ := u
  intro r hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  clear hr
  rcases x with c | ask
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
    exact kept_call h hy
  cases ask with
  | fix t => obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz; exact kept_call h hy
  | draw i =>
    obtain ⟨⟨a, s', T'⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
    rw [lawWith_call] at hy
    have l := (of_leaves (engine_later h.fresh _) hy).1
    have k := of_leaves (P := fun y : Option S.E.Dg × S.E.Real => y.2.count = if y.1 = none then s.count else
        update s.count (S.holder i) (s.count (S.holder i) + 1)) (by
      simp only [engine]
      split
      exacts [leaves_map (leaves_all (fun _ => (if_neg nofun).symm) _), leaves_pure (if_pos rfl).symm]) hy
    cases a
    · exact h.later l (k.trans (if_pos rfl))
    · refine ⟨l.fresh, fun j => ?_, fun j y hy => l.named _ _ _ (h.names j y hy), fun j kid pts e =>
        let ⟨n, o, a, b⟩ := h.keys j kid pts e; ⟨n, o, l.passed _ _ _ _ a, b⟩⟩
      rw [show s'.count = _ from k.trans (if_neg nofun)]
      by_cases e : j = i
      · subst e; simp only [update_self]; exact congrArg (· + 1) (h.salts j)
      · simpa only [update_of_ne e, update_of_ne (S.holder.injective.ne e)] using h.salts j
  | start i x =>
    obtain ⟨⟨a, s', T'⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
    have k := kept_call h hy
    rw [lawWith_call] at hy
    have named := of_leaves (P := fun y : Option (S.E.Dg × (S.E.H → S.E.Mac)) × S.E.Real => ∀ b ∈ y.1,
        Named b.1 (y.2.runs (S.holder i) (s.count (S.holder i)))) (by
      simp only [engine]
      split
      · exact leaves_pure nofun
      · split
        exacts [leaves_any fun _ => leaves_pure fun b hb => by cases hb; dsimp only; rw [put_same]; rfl, leaves_pure nofun]) hy
    rcases a with _ | ⟨rid, macs⟩
    · exact k
    · refine ⟨k.fresh, k.salts, fun j y hy => ?_, k.keys⟩
      by_cases e : j = i
      · subst e
        simp only [update_self, List.mem_append, List.mem_singleton] at hy
        obtain hy | rfl := hy
        exacts [k.names _ _ hy, h.salts j ▸ named _ rfl]
      · exact k.names j y (by simpa only [update_of_ne e] using hy)
  | join i n y =>
    simp only [host] at hz
    split at hz
    · obtain ⟨⟨a, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
      have k := kept_call h hy
      cases a <;> first | exact k.shut _ _ | exact k
    · obtain rfl := mem_lawWith_pure.1 hz; exact h
  | round i n y =>
    simp only [host] at hz
    split at hz
    · obtain ⟨⟨a, v⟩, hy, rfl⟩ := mem_lawWith_map.1 hz
      have k := kept_call h hy
      cases a <;> first | exact k.shut _ _ | exact k
    · obtain rfl := mem_lawWith_pure.1 hz; exact h
  | verdict i n y =>
    simp only [host] at hz
    split at hz
    · rename_i run rid e
      obtain ⟨v, hv, hz⟩ := mem_lawWith_seq.1 hz
      obtain ⟨v', hv', hz⟩ := mem_lawWith_seq.1 hz
      have k := kept_call h hv
      rw [lawWith_call] at hv'
      obtain rfl := idle (c := .result (S.holder i) run) rfl hv'
      have named := k.names i _ (List.mem_of_getElem? e)
      cases c : v.2.1.runs (S.holder i) run <;> simp only [c, Run.result] at hz named <;> obtain rfl := mem_lawWith_pure.1 hz
      any_goals exact k.shut _ _
      refine ⟨k.fresh, k.salts, (k.shut i n).names, fun j kid pts e' => ?_⟩
      by_cases d : j = i
      · subst d
        simp only [update_self, update_apply] at e'
        split_ifs at e' with q
        · subst q; cases e'; exact ⟨run, _, c.trans (by rw [show _ = rid from named]), rfl, rfl⟩
        · exact k.keys _ _ _ e'
      · exact k.keys j kid pts (by simpa only [update_of_ne d] using e')
    · obtain rfl := mem_lawWith_pure.1 hz; exact h
  | under kid x =>
    simp only [host] at hz
    split at hz
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
      obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
      rw [(mem_lawWith_sample.1 hy').2]; exact h
    · obtain rfl := mem_lawWith_pure.1 hz; exact h
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
