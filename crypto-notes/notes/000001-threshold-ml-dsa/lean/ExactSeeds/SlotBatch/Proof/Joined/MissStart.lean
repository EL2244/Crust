import ExactSeeds.SlotBatch.Proof.Joined.MissStep
/-! # The invariant at a start -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l l' : Low J h} {s s' : J.E.Sim}

theorem TopOk.start (ok : TopOk s l) (lo : LowOk l) (lo' : LowOk l') {i n rid} {B : J.E.Record} {L : J.E.Copy}
    {T₀ T' : J.E.Track} (gr : Grows l l') (pg : l'.pages = l.pages) (hon : i ∉ J.E.corrupt)
    (un : ∀ rid' ms g, Unoffered l' rid' ms g → Unoffered l rid' ms g)
    (rec' : ∀ rid' ≠ rid, l'.s.records rid' = l.s.records rid')
    (st : ∀ i' n', (i', n') ≠ (i, n) → l'.s.stand i' n' = l.s.stand i' n') (st' : l'.s.stand i n = .joined rid)
    (new : ∀ B, l.s.records rid = some B → B.priv i = none) (hB : l'.s.records rid = some B) (hp : (B.priv i).isSome)
    (ht : i ∈ B.req.prog.targets) (L1 : L.req = B.req) (L2 : L.view = ⟨rid, []⟩)
    (er : s'.runs = put s.runs i n (.joining L)) (es : s'.sent = s.sent) (et : s'.told = s.told)
    (ek : s'.tracks = update s.tracks rid (some T')) (al : T'.main = T₀.main ∧ T'.doomed = T₀.doomed ∧ T'.stage = T₀.stage ∧
      T'.record = T₀.record ∧ ∀ j, (T'.macs j).isSome → j = i ∨ (T₀.macs j).isSome)
    (h₀ : s.tracks rid = some T₀ ∨ (s.tracks rid = none ∧ T₀.main = ⟨rid, []⟩ ∧ T₀.stage = 0 ∧
      T₀.record (.coin false) = none ∧ ∀ j, T₀.macs j = none)) (nice : Nice B.req.prog) : TopOk s' l' := by
  have seen : ∀ r, l'.seen r = l.seen r := fun r => by rw [Low.seen, pg]; rfl
  have hold : ∀ {j m M}, Holds s' j m M → ((j, m) = (i, n) ∧ M = L) ∨ ((j, m) ≠ (i, n) ∧ Holds s j m M) := fun {j m M} a => by
    unfold Holds at a ⊢
    rw [er] at a
    by_cases e : (j, m) = (i, n)
    · cases e; rw [put_same] at a
      exact .inl ⟨rfl, a.elim (fun a => by cases a; rfl) fun a => by cases a⟩
    · exact .inr ⟨e, by rwa [put_ne _ _ e] at a⟩
  have runs : ∀ {j m}, (j, m) ≠ (i, n) → s'.runs j m = s.runs j m := fun e => by rw [er, put_ne _ _ e]
  have lone : ∀ {m M}, Holds s i m M → M.view.rid ≠ rid := fun a e => by
    obtain ⟨-, ⟨B₁, k1, -, k3⟩, -⟩ := ok.run _ _ _ a
    rw [new B₁ (e ▸ k1)] at k3; cases k3
  have old : ∀ {r U B₁}, s'.tracks r = some U → l.s.records r = some B₁ → ∃ U₀, s.tracks r = some U₀ ∧ U.main = U₀.main ∧
      U.doomed = U₀.doomed := fun {r U B₁} e hr => by
    rw [ek] at e
    by_cases k : r = rid
    · subst k; rw [update_self] at e; cases e
      exact ⟨T₀, h₀.resolve_right fun x => ok.tracked r (by simp [hr]) x.1, al.1, al.2.1⟩
    · exact ⟨U, by rwa [update_of_ne k] at e, rfl, rfl⟩
  have calm : ∀ {r P U U₀}, Calm s l r P U₀ → U.main = U₀.main → U.stage = U₀.stage → U.record = U₀.record → Calm s' l' r P U :=
    fun {r P U U₀} c e1 e2 e3 => ⟨by rw [e1, e2]; exact c.stage, by rw [seen, e1, e2]; exact c.named,
      by rw [e3, c.coin, AllSent, AllSent, key, key, e1, es], fun ms g u τ eτ t => c.dead ms g (un _ _ _ u) τ (e3 ▸ eτ)
        (Through.back lo lo' gr (un _ _ _ u) (by rw [key, ← e1]; exact t))⟩
  refine ⟨fun j m M a => ?_, fun j m M a => ?_, fun j m m' M M' a a' e => ?_, fun j m M a => ?_, fun r a => ?_,
    fun r U e => ?_, fun r d j a => ?_, fun d j a => ?_⟩
  · rcases hold a with ⟨e, rfl⟩ | ⟨e, a⟩
    · cases e; rw [L1, L2]
      refine ⟨hon, ⟨B, hB, rfl, hp⟩, ht, fun rid' x => ?_⟩
      rw [st'] at x
      rcases x with x | ⟨_, x⟩ <;> cases x; rfl
    · obtain ⟨k1, ⟨B₁, k2, k3, k4⟩, k5, k6⟩ := ok.run _ _ _ a
      obtain ⟨B', m1, m2, m3⟩ := gr.records _ B₁ k2
      exact ⟨k1, ⟨B', m1, m2.trans k3, m3 _ k4⟩, k5, fun rid' x => k6 rid' (st _ _ e ▸ x)⟩
  · rcases hold (.inl a) with ⟨-, rfl⟩ | ⟨e, -⟩
    · rw [L2]
    · exact ok.joining j m M (runs e ▸ a)
  · rcases hold a with ⟨c, rfl⟩ | ⟨-, a⟩ <;> rcases hold a' with ⟨c', rfl⟩ | ⟨-, a'⟩
    · cases c; cases c'; rfl
    · cases c; exact (lone a' (by rw [← e, L2])).elim
    · cases c'; exact (lone a (by rw [e, L2])).elim
    · exact ok.once _ _ _ _ _ a a' e
  · rcases hold (.inr a) with ⟨e, -⟩ | ⟨e, x⟩
    · cases e; rw [er, put_same] at a; cases a
    · obtain ⟨k1, k2, k3⟩ := ok.live j m M (runs e ▸ a)
      obtain ⟨-, ⟨B₁, b1, -⟩, -⟩ := ok.run _ _ _ x
      refine ⟨pg ▸ k1, k2.mono gr.table, fun U eU nd => ?_⟩
      obtain ⟨U₀, e0, e1, e2⟩ := old eU b1
      rw [key, e1, es]; exact k3 U₀ e0 (e2 ▸ nd)
  · rw [ek]
    by_cases k : r = rid
    · rw [k, update_self]; simp
    · rw [update_of_ne k]; exact ok.tracked r (rec' r k ▸ a)
  · rw [ek] at e
    by_cases k : r = rid
    · subst k; rw [update_self] at e; cases e
      rcases h₀ with h₀ | ⟨n1, n2, n3, n4, n5⟩
      · obtain ⟨B₁, c1, c2, c3, c4, c5, c6, c7⟩ := ok.track _ T₀ h₀
        obtain ⟨B', m1, m2, m3⟩ := gr.records _ B₁ c1
        obtain rfl : B = B' := Option.some.inj (hB.symm.trans m1)
        refine ⟨B, hB, al.1 ▸ c2, by rw [al.1, m2]; exact c3.mono gr.table, fun j a => (al.2.2.2.2 j a).elim (· ▸ hp)
          fun a => m3 j (c4 j a), by rw [al.2.2.1, seen]; exact c5, by rw [al.2.2.2.1, pg]; exact c6, fun nd => ?_⟩
        rw [m2]; exact calm (c7 (al.2.1 ▸ nd)) al.1 al.2.2.1 al.2.2.2.1
      · have np : l.pages r = none := by
          by_contra c
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 c
          obtain ⟨B₁, d1, -⟩ := lo.page _ y hy
          exact ok.tracked r (by simp [d1]) n1
        have sn : l'.seen r = (0, 0) := by rw [seen, Low.seen, np]; rfl
        have ml : T'.main.len = 0 := by rw [al.1, n2]; rfl
        refine ⟨B, hB, by rw [al.1, n2], .nil (by rw [al.1, n2]), fun j a => (al.2.2.2.2 j a).elim (· ▸ hp)
          fun a => by simp [n5] at a, by rw [al.2.2.1, n3, sn], fun _ => by rw [al.2.2.2.1, n4], fun _ => ⟨by rw [al.2.2.1, n3, ml]; simp,
          ?_, ?_, fun _ _ _ τ eτ => by rw [al.2.2.2.1, n4] at eτ; cases eτ⟩⟩
        · rw [sn, al.2.2.1, n3]; funext p; exact (if_neg fun x => by omega).symm
        · rw [al.2.2.2.1, n4]
          exact ⟨fun x => (x rfl).elim, fun x => by have := x.1; have := nice.tied; omega⟩
    · rw [update_of_ne k] at e
      obtain ⟨B₁, c1, c2, c3, c4, c5, c6, c7⟩ := ok.track _ U e
      exact ⟨B₁, (rec' r k).trans c1, c2, c3.mono gr.table, c4, seen r ▸ c5, pg ▸ c6, fun nd => calm (c7 nd) rfl rfl rfl⟩
  · obtain ⟨r', B₁, ms, k1, k2, k3, k4, k5⟩ := ok.sent r d j (es ▸ a)
    obtain ⟨B', m1, m2, m3⟩ := gr.records _ B₁ k1
    refine ⟨r', B', ms, m1, m2 ▸ leads_mono gr.table k2, m3 _ k3, fun U eU => ?_, fun m M x e => ?_⟩
    · obtain ⟨U₀, e0, e1, e2⟩ := old eU k1
      rw [e1, e2]; exact k4 U₀ e0
    · rcases hold x with ⟨c, rfl⟩ | ⟨c, x⟩
      · cases c; rw [L2] at e; subst e
        rw [new B₁ k1] at k3; cases k3
      · rw [runs c]; exact k5 m M x e
  · obtain ⟨r', B₁, ms, k1, k2, k3⟩ := ok.told d j (et ▸ a)
    obtain ⟨B', m1, m2, -⟩ := gr.records _ B₁ k1
    refine ⟨r', B', ms, m1, m2 ▸ leads_mono gr.table k2, fun U eU nd => ?_⟩
    obtain ⟨U₀, e0, e1, e2⟩ := old eU k1
    rw [m2, key, e1, es]; exact k3 U₀ e0 (e2 ▸ nd)
end ExactSeeds.SlotBatch.Joined.Proof.Miss
