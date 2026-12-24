import Seed.Proof.EpochRealForgePath
/-! # Until a post is forged, checked signatures and ideal ones give the same answers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (XCall XDraws xAnswer sState expand)
variable {w : World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws} {e : w.KeysDraws}

variable (seeds pk ψ d e) in
/-- The host with the phase's ideal signatures. -/
def ideal : (x : w.Inner) → w.State → x.Reply × w.State
  | .keys x, σ => let o := KeysOpen.serve w.kem e (.play x) σ.2; (o.1, σ.1, o.2)
  | x, σ => host seeds pk ψ d e x σ
local notation "H" => host seeds pk ψ d e
local notation "J" => ideal seeds pk ψ d e
def Alike (τ τ' : Phase.Scene Zp w.τ) : Prop := τ.corrupt = τ'.corrupt ∧ τ.wiped = τ'.wiped ∧ τ.exposed = τ'.exposed ∧
  τ.mem = τ'.mem ∧ τ.log = τ'.log ∧ τ.secret = τ'.secret
def Like (n : Bool) (σ σ' : w.State) : Prop := σ.1 = σ'.1 ∧ σ.2.named = σ'.2.named ∧ σ.2.held = σ'.2.held ∧
  Alike σ.2.keys σ'.2.keys ∧ (n = true ∨ σ.2.keys.fixed ⊆ σ'.2.keys.fixed)
def Plain (u : w.Inner) : Prop := (∀ j x, u ≠ .keys (.act (.round j x))) ∧ ∀ t, u ≠ .keys (.act (.fix t))
theorem like_step {n} (u : w.Inner) (hu : Plain u) (σ σ' : w.State) (h : Like n σ σ') :
    (H u σ).1 = (J u σ').1 ∧ Like n (H u σ).2 (J u σ').2 := by
  obtain ⟨xs, nm, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, hd⟩ := σ
  obtain ⟨xs', nm', ⟨_, _, _, _, _, _, _, _, _, _, _⟩, hd'⟩ := σ'
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩ := h
  cases u with
  | begin r u a =>
    cases nm
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (List.Subset.refl _)⟩
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
  | keys y =>
    cases nm with
    | none => cases y <;> exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    | some m =>
      cases y with
      | act a =>
        cases a with
        | round j x => exact absurd rfl (hu.1 j x)
        | fix t => exact absurd rfl (hu.2 t)
        | erase j => exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
        | corrupt j =>
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          simp only [host, ideal, KeysOpen.serve, act, KeysOpen.act, Phase.Host.step]
          split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
      | peek a => cases a <;> exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
      | _ => exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
theorem act_like (g : Phase.Host Zp w.τ) {τ τ' : Phase.Scene Zp w.τ} (h : Alike τ τ') (j) {x : Phase.Inbox Zp w.τ}
    (h1 : ∀ s i y, x.1 s i = some y → i ∈ τ.exposed ∨ (i, y.1, y.2.1) ∈ τ.log)
    (h2 : ∀ s i y, x.2 s i = some y → i ∈ τ.exposed ∨ (i, y.1, y.2) ∈ τ.log) :
    (act g τ (.round j x)).1 = (KeysOpen.act g τ' (.round j x)).1 ∧
      Alike (act g τ (.round j x)).2 (KeysOpen.act g τ' (.round j x)).2 ∧
      (KeysOpen.act g τ' (.round j x)).2.fixed = τ'.fixed := by
  have fl : g.filtered { τ with exposed := univ } x = g.filtered τ' x := by
    refine Prod.ext (funext₂ fun s i => ?_) (funext₂ fun s i => ?_)
    · rcases c : x.1 s i with _ | y
      · simp only [Phase.Host.filtered, c, Option.filter_none]
      · simp only [Phase.Host.filtered, c, Phase.Host.Counts, Option.filter_some, mem_univ, true_or, ← h.2.2.1,
          ← h.2.2.2.2.1, h1 s i y c]
    · rcases c : x.2 s i with _ | y
      · simp only [Phase.Host.filtered, c, Option.filter_none]
      · simp only [Phase.Host.filtered, c, Phase.Host.Counts, Option.filter_some, mem_univ, true_or, ← h.2.2.1,
          ← h.2.2.2.2.1, h2 s i y c]
  have o : g.out { τ with exposed := univ } j x = g.out τ' j x := by
    simp only [Phase.Host.out, fl, ← h.1, ← h.2.1, ← h.2.2.2.1]
  have fam : g.family τ = g.family τ' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := τ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := τ'
    obtain ⟨-, -, -, rfl, -⟩ := h
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := τ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := τ'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [act, KeysOpen.act, o, Phase.Host.reply, Phase.Host.step, fam]
  split_ifs
  · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · generalize g.out _ j x = a
    rcases a with _ | ⟨m, y⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · refine ⟨rfl, ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩, rfl⟩ <;> dsimp only <;> congr!

variable (pk d) in
/-- The call hands in a signature under π's unread phase key on a post that was not made. -/
def Forged (π : w.Pr) (s : Option w.Run) (σ : w.State) (x : w.Call) : Prop := π ∉ (bk pk d σ.1).exposedTail ∧
  ∃ r ∈ s, ∃ o ∈ offered r π x, w.key.verify (pk π) o.1 o.2 ∧ o.1 ∉ σ.2.keys.log
theorem counts_of {r : w.Run} {σ : w.State} (hs : Synced pk d σ.1 r σ.2.keys) {x : w.Call}
    (hf : ∀ π, ¬ Forged pk d π (some r) σ x) {i m g} (hv : ∃ v ∈ (if i ∈ parties r then
      (r.2 i).map (·.2.elim pk Prod.snd) else none), w.key.verify v m g)
    (ho : ∀ π, i ∈ parties r → (r.2 i).bind (·.2.getLeft?) = some π → (m, g) ∈ offered r π x) :
    i ∈ σ.2.keys.exposed ∨ m ∈ σ.2.keys.log := by
  obtain ⟨v, h1, h2⟩ := hv
  split_ifs at h1 with hi
  swap
  · cases h1
  refine or_iff_not_imp_right.2 fun c => hs.exposed ▸ Session.Frame.mem_bared.2 ⟨hi, ?_⟩
  rcases hx : r.2 i with _ | ⟨k, π | u⟩ <;> rw [hx] at h1 ho <;> cases h1
  · refine ⟨_, rfl, fun ⟨ρ, p1, _, _, p4⟩ => ?_⟩
    obtain rfl : π = ρ := Sum.inl.inj (congrArg Prod.snd p4)
    exact hf π ⟨p1, r, rfl, (m, g), ho π hi rfl, h2, c⟩
  · exact ⟨_, rfl, fun ⟨ρ, _, _, _, p4⟩ => nomatch congrArg Prod.snd p4⟩
theorem offered_mem {r : w.Run} {π j x sg c i} (hi : i ∈ parties r) (hπ : (r.2 i).bind (·.2.getLeft?) = some π) (t) :
    (∀ y, x.1 t i = some y → ((i, y.1, y.2.1), sg false t i) ∈ offered r π (.round j x sg c)) ∧
      ∀ y, x.2 t i = some y → ((i, y.1, y.2), sg true t i) ∈ offered r π (.round j x sg c) := by
  constructor <;> intro y hy <;> refine List.mem_flatMap.2 ⟨i, mem_toList.2 (mem_filter.2 ⟨hi, hπ⟩),
    List.mem_flatMap.2 ⟨t, by cases t <;> simp, ?_⟩⟩ <;> simp [hy]
theorem note_same {σ : Type} {h : (x : w.Inner) → σ → x.Reply × σ} {x : w.Call} (hx : ∀ t sg, x ≠ .fix t sg)
    (s : Option w.Run × Bool) (u : σ) : (exec h (front x s) u).1.2.2 = s.2 := by
  obtain ⟨o, n⟩ := s
  cases x with
  | fix t sg => exact absurd rfl (hx t sg)
  | round => cases o <;> simp only [front, exec_bind, exec_pure]
  | _ =>
    simp only [front]
    repeat' first | rfl | simp only [exec_pure, exec_map] | split_ifs | rw [exec_bind]

theorem like_front {s : Option w.Run × Bool} {σ σ' : w.State} (hi : Inv pk d s.1 σ) (h : Like s.2 σ σ') (x : w.Call)
    (hf : ∀ π, ¬ Forged pk d π s.1 σ x) : (exec H (front x s) σ).1 = (exec J (front x s) σ').1 ∧
      Like (exec H (front x s) σ).1.2.2 (exec H (front x s) σ).2 (exec J (front x s) σ').2 := by
  have pl : ∀ y, Plain (w := w) (.seed y) := fun _ => ⟨nofun, nofun⟩
  by_cases c : (∀ t sg, x ≠ .fix t sg) ∧ ∀ j y sg c, x ≠ .round j y sg c
  · rw [note_same c.1]
    exact exec_rel like_step (only_front x pl (fun _ _ _ => ⟨nofun, nofun⟩)
      (fun _ => ⟨⟨nofun, nofun⟩, nofun, nofun⟩) (fun t sg a => absurd a (c.1 t sg))
      (fun y a => ⟨fun _ _ b => a (by cases b; rfl), fun _ b => a (by cases b; rfl)⟩) (fun _ => ⟨nofun, nofun⟩)
      (fun j y sg g a => absurd a (c.2 j y sg g)) (fun _ _ => ⟨nofun, nofun⟩) s) h
  obtain ⟨o, n⟩ := s
  cases x with
  | round j y sg g =>
    cases o with
    | none => exact ⟨rfl, h⟩
    | some r =>
      simp only [front, exec_bind, exec_pure]
      obtain ⟨a1, a2⟩ := exec_rel (h := H) (h' := J) like_step (only_listed (fun _ => pl _) r) h
      obtain ⟨b1, b2⟩ := exec_listed (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) r σ
      obtain ⟨m, -, i2, -⟩ := hi.set r rfl
      obtain ⟨m, i1, -⟩ := (hi.keep b2.keep).set r rfl
      rw [← a1]
      generalize exec H (listed r) σ = a at a2 b1 b2 i1
      generalize (exec J (listed r) σ').2 = a' at a2
      obtain ⟨k1, k2, k3⟩ := act_like (KeysOpen.hostAt w.kem e.1 m.1) a2.2.2.2.1 j (x := verified a.1 y sg)
        (fun t i z hz => by
          obtain ⟨z1, z2⟩ := Option.filter_eq_some_iff.1 hz
          rw [b2.2.2.1]
          exact counts_of i2 hf (b1 ▸ of_decide_eq_true z2 :) fun π p q => (offered_mem p q t).1 z z1)
        fun t i z hz => by
          obtain ⟨z1, z2⟩ := Option.filter_eq_some_iff.1 hz
          rw [b2.2.2.1]
          exact counts_of i2 hf (b1 ▸ of_decide_eq_true z2 :) fun π p q => (offered_mem p q t).2 z z1
      have k : (H (.keys (.act (.round j (verified a.1 y sg)))) a.2).1 =
          (J (.keys (.act (.round j (verified a.1 y sg)))) a').1 ∧
          Like n (H (.keys (.act (.round j (verified a.1 y sg)))) a.2).2
            (J (.keys (.act (.round j (verified a.1 y sg)))) a').2 := by
        simp only [host, ideal, KeysOpen.serve, ← a2.2.1, i1.named]
        refine ⟨congrArg some k1, a2.1, rfl, a2.2.2.1, k2, a2.2.2.2.2.imp_right fun f => ?_⟩
        dsimp only
        rwa [k3, (act_round _ _ _ _).2.2.2.1]
      simp only [ask, exec_call]
      rw [← k.1]
      generalize H (.keys (.act (.round j (verified a.1 y sg)))) a.2 = b at k
      generalize (J (.keys (.act (.round j (verified a.1 y sg)))) a').2 = b' at k
      have := exec_rel (h := H) (h' := J) like_step
        (p := (b.1.join.join.map fun z => signPost r j z g).getD (pure none))
        (by
          cases b.1.join.join
          exacts [trivial, only_signPost _ _ _ _ (fun _ _ => pl _) fun _ => ⟨nofun, nofun⟩]) k.2
      exact ⟨by rw [this.1], this.2⟩
  | fix t sg =>
    cases o with
    | none => exact ⟨rfl, h⟩
    | some r =>
      simp only [front, exec_bind]
      obtain ⟨a1, a2⟩ := exec_rel (h := H) (h' := J) like_step (only_gather (g := fun j =>
        ask (.seed (.signed (.verifyKey (.inr (w.p.party r.1 j)))))) (fun _ => only_call (pl _)) (parties r)
          (w.blank, w.blank)) h
      obtain ⟨b1, b2⟩ := exec_gather (h := H) (I := Still pk d σ) (g := fun j =>
        ask (.seed (.signed (.verifyKey (.inr (w.p.party r.1 j))))))
        (v := fun j => Session.Real.keysOf (signing pk) (expand d).2 (.inr (w.p.party r.1 j)))
        (fun j s i => ⟨rfl, i.trans ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩⟩) (parties r) (w.blank, w.blank) (.refl σ)
      rw [← a1]
      generalize exec H (gather _ (w.blank, w.blank) _) σ = a at a2 b1 b2
      generalize (exec J (gather _ (w.blank, w.blank) _) σ').2 = a' at a2
      obtain ⟨c1, c2⟩ := exec_rel (h := H) (h' := J) like_step (only_gather (g := fun j =>
        ask (.seed (.signed (.vouch (w.p.party r.1 j) (.inl (r.1, j, t)) (sg j))))) (fun _ => only_call (pl _))
          (parties r) false) a2
      obtain ⟨d1, d2⟩ := exec_gather (h := H) (I := Still pk d σ) (g := fun j =>
        ask (.seed (.signed (.vouch (w.p.party r.1 j) (.inl (r.1, j, t)) (sg j)))))
        (v := fun j => decide ((w.sig true).verify (Session.Real.keysOf (signing pk) (expand d).2
          (.inr (w.p.party r.1 j))).1 (.inl (w.hash (.inr (r.1, j, t)))) (sg j) ∧
            (w.p.party r.1 j, Sum.inl (r.1, j, t)) ∉ told σ.1 ∧ w.p.party r.1 j ∉ (bk pk d σ.1).corrupt))
        (fun j s i => ⟨by
          unfold bk
          rw [← i.1, ← i.2.1]
          exact decide_eq_decide.2 Iff.rfl, i.trans ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩⟩) (parties r) false b2
      rw [← c1]
      generalize exec H (gather _ false _) a.2 = b at c2 d1 d2
      generalize (exec J (gather _ false _) a').2 = b' at c2
      split_ifs with ce
      swap
      · exact ⟨rfl, c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2.imp_left fun f => by simp [show n = true from f]⟩
      obtain ⟨m, i1, i2, i3⟩ := hi.set r rfl
      have nb : b.2.2.named = some m := d2.2.2.1 ▸ i1.named
      simp only [exec_bind, exec_map, exec_pure, ask, exec_call, host, ideal, KeysOpen.serve, ← c2.2.1, nb, act,
        KeysOpen.act, Phase.Host.step]
      obtain ⟨f1, -, f3, f4, f5⟩ := c2
      refine ⟨trivial, f1, rfl, f3, by split_ifs <;> exact f4, or_iff_not_imp_left.2 fun nn => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_exists, not_and] at nn
      dsimp only
      split_ifs with cf
      · dsimp only
        rw [← f4.1, ← f4.2.2.2.1]
        convert List.cons_subset_cons _ (f5.resolve_left nn.1)
      refine absurd (ce.trans (card_le_card fun j hj => ?_)) cf
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      refine (@mem_filter _ _ (_) _ _).2 ⟨i1.same ▸ j1, ?_⟩
      have := nn.2 j j1
      rw [b1] at j2
      rw [d1] at this
      simp only [if_pos j1, decide_eq_true_eq, not_and, not_not] at this j2
      unfold Phase.Host.Signed
      rw [← f4.1, ← f4.2.2.2.2.1, d2.2.2.1]
      exact or_iff_not_imp_right.2 fun q => i2.corrupt j j1 (this j2 fun z => q (i3 _ _ j t i1.size.2 z))
  | _ => exact absurd ⟨nofun, nofun⟩ c
end Seed.EpochReal.World
