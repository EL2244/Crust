-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapSend`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleFlight
import MoulinHelped.Adaptive.Static.Proof.Fast.GapSendAlg
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Box rows back boxL boxR)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {C : Crowd G} {key : KeyInfo} {F : Flying G} {y : OnlineMove G}

def Flying.less (F : Flying G) (γ : Shift G) : Flying G := { F with a := lower γ F.a, s := Gap.less F.s γ }
theorem flying_less {c a x} {P : PostCommit G Unit} (h : ∀ key share, .store key share ∉ P.asks g) :
    (flying g c (lower γ a) x P (less s γ)).getLeft? = (flying g c a x P s).getLeft?.map (·.less γ) := by
  have e : (less s γ).called g (lower γ a) P = less (s.called g a P) γ := less_calls _ _ fun k sh m => absurd m (h k sh)
  unfold flying
  rw [e]
  cases P.head g <;> rfl
theorem flight_less (W : Well w g s ds) (h : flightOf g s y = some F) : flightOf g (less s γ) y = some (F.less γ) ∧ Grows s F.s := by
  cases y with
  | fastSign c ts msg x =>
    simp only [flightOf, briefOf] at h ⊢
    rcases ha : s.runs[c]? with _ | a <;> rw [ha] at h
    · cases h
    rw [less_at ha]
    dsimp only at h ⊢
    rw [show (lower γ a).result = a.result from rfl]
    rcases hk : a.result with _ | _ | pool <;> rw [hk] at h
    · cases h
    · cases h
    dsimp only at h ⊢
    split_ifs at h with o
    swap
    · cases h
    have e : (less s γ).briefed c (lower γ a) pool ts msg = less (s.briefed c a pool ts msg) γ := by
      simp only [State.briefed, less, List.map_append, List.map_set]; rfl
    rw [if_pos (c := (less s γ).Opens (lower γ a) pool ts ∧ (lower γ a).party ∈ (lower γ a).transcript.task.signers) o, e, less_size]
    refine ⟨(flying_less (a := a.short ts msg) fun k sh m => ?_).trans (congrArg _ h), ?_⟩
    · rw [short_eq] at m; exact nomatch List.mem_singleton.1 m
    · obtain ⟨f, k, -, rfl⟩ := flying_inl h
      exact (grows_set (s' := s.briefed c a pool ts msg) (a' := a.left pool ts) ha rfl rfl (iff_of_true ⟨_, rfl⟩ ⟨_, hk⟩) (l := [a.short ts msg])
        (fun x hx => List.mem_singleton.1 hx ▸ rfl) rfl ⟨rfl, rfl⟩).trans
        (grows_same (called_runs ..) ⟨by rw [called_side], by rw [called_side]⟩)
  | fastNext c r x =>
    simp only [flightOf, onwardOf] at h ⊢
    rw [show (less s γ).fast = s.fast from rfl]
    rcases ha : s.runs[c]? with _ | a <;> rw [ha] at h
    · cases h
    rcases hk : s.fast.waits.lookup c with _ | k <;> rw [hk] at h
    · cases h
    rw [less_at ha]
    have e : (less s γ).onward c (lower γ a) r = less (s.onward c a r) γ := by simp only [State.onward, less, List.map_set]; rfl
    dsimp only at h ⊢
    rw [e]
    refine ⟨(flying_less (a := a.on r) fun key sh m => ?_).trans (by rw [h]; rfl), ?_⟩
    · obtain ⟨a', ha', C, hC, ⟨-, _, key', _, -, hd⟩, -⟩ := W.shorts.waits c k (mem_of_lookup hk)
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      obtain ⟨C', hC', fine⟩ := W.tidy.runs a (List.mem_of_getElem? ha)
      obtain rfl := Option.some.inj (hC.symm.trans hC')
      rw [Crowd.brief_next fine.under.1 hd] at m
      rcases Crowd.brief_asks _ m with e | ⟨-, e⟩
      exacts [Bool.false_ne_true e, nomatch e]
    · obtain ⟨f, k', -, rfl⟩ := flying_inl h
      exact (grows_set (s' := s.onward c a r) (a' := a.on r) ha rfl rfl .rfl (l := []) nofun (List.append_nil _).symm ⟨rfl, rfl⟩).trans
        (grows_same (called_runs ..) ⟨by rw [called_side], by rw [called_side]⟩)
  | _ => cases h
theorem heard_less (F : Flying G) (r : Option Vals) : (F.less γ).heard r = ((F.heard r).1, less (F.heard r).2 γ) := by
  unfold Flying.heard marked
  show State.flew (if r.isSome ∨ ∀ v, F.f.holds v then _ else _) .. = _
  split_ifs <;> simp only [State.flew, Flying.less, less, List.map_set] <;> rfl
theorem held_less {no j} (h : ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = no) : (less s γ).sharesOf no j = s.sharesOf no j - γ no j := by
  obtain ⟨a, ha, e⟩ := h
  unfold State.sharesOf
  rw [show (less s γ).runs = s.runs.map (lower γ) from rfl, List.find?_map]
  show ((s.runs.find? fun b => b.party = j ∧ b.own.1 = no).map _).elim _ _ = _
  cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = no with
  | none => exact absurd (decide_eq_true e) (List.find?_eq_none.1 hx a ha)
  | some x =>
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    show x.own.2 - γ x.own.1 x.party = _
    rw [this.1, this.2]; rfl

theorem Tied.landed (J : Tied g w F.s ds p γ b b') (run : F.s.runs[F.c]? = some F.a) {r e e'} (tables : e'.pads = e.pads ∧ e'.marks = e.marks)
    (keys : ∀ j d, (e.marks j d).isSome ↔ (marked F.a F.f r F.s).Marked j d) (guards : e'.guards = b'.guards)
    (noted : ∀ C ∈ w.crowds ds, ∀ S key K, C.t = .batch S key K → Noted g C key e') : Tied g w (F.heard r).2 ds p γ e e' := by
  have runs : (marked F.a F.f r F.s).runs = F.s.runs ∧ (marked F.a F.f r F.s).fast.extra = F.s.fast.extra := by
    unfold marked; split_ifs <;> exact ⟨rfl, rfl⟩
  have grow := grows_set (s := F.s) (s' := { (F.heard r).2 with fast := F.s.fast }) (l := []) run
    (a' := { F.a with log := (F.f, { sum := r.getD 0 }) :: F.a.log }) rfl rfl .rfl nofun
    ((congrArg (List.set · _ _) runs.1).trans (List.append_nil _).symm) ⟨rfl, rfl⟩
  have J' := J.grow grow
  exact ⟨J'.rids, J'.due, J'.plain, fun C hC S key K ht => ⟨guards ▸ (J'.batch C hC S key K ht).1.grow fun _ => .rfl, noted C hC S key K ht⟩,
    tables, keys, runs.2.trans J.extra⟩
variable (hG : G.Ok) (W : Well w g s ds) (J : Tied g w s ds p γ b b') (hC : (w.crowds ds)[C.no]? = some C) (L : Flies g s C key F)
include W hC L
theorem Flies.last (l : ∀ j ∈ (C.t.signers \ G.corrupt).erase F.a.party, s.Marked j F.a.transcript) : ∀ j ∈ C.t.signers \ G.corrupt,
    Armed s C.no j ∧ (4 ≤ C.at F.a.transcript → s.Marked j (back F.a.transcript 1)) := fun j hj => by
  have u := L.under.1
  by_cases e : j = F.a.party
  · refine ⟨e ▸ L.armed, fun h4 => ?_⟩
    rcases L.before with ⟨h3, -⟩ | ⟨x, r, -, ea, -, m⟩
    · omega
    · rw [e, ea]; exact m
  · have m := l j (mem_erase.2 ⟨e, hj⟩)
    obtain ⟨a, ha, rfl, na, -, sh, -⟩ := W.tidy.mark_run hC W.shorts m u
    exact ⟨W.tidy.ready_of hC ha na (.inl sh.1), fun h4 => by
      rw [back_eq u (by omega)]; exact W.tidy.mark_before hC W.shorts m u (by omega) (by omega)⟩
theorem Flies.entered : ∀ j ∈ C.t.parties \ G.corrupt, ∃ a ∈ F.s.runs, a.party = j ∧ a.own.1 = C.no := fun j hj => by
  obtain ⟨a, ha, -, na, k⟩ := L.armed
  obtain ⟨x, hx, e, nx⟩ := W.tidy.all_entered hC L.forms.1.1.1 ha na (.inr k) j hj
  obtain ⟨x', hx', e1, e2, -⟩ := L.later x hx
  exact ⟨x', hx', e1.trans e, e2 ▸ nx⟩
include J
theorem Flies.totals_less {x : Output} (h1 : x ≠ .wideMask) (h2 : x ≠ .part) (h3 : x ≠ .macKeys) (h4 : x ≠ .pad) :
    (less F.s γ).secrets (lower γ F.a) x = C.tot x := by
  rw [← L.totals W.tidy hC J.extra h1 h2]
  simp only [State.secrets, show (lower γ F.a).transcript = F.a.transcript from rfl, show (lower γ F.a).own.1 = F.a.own.1 from rfl,
    show (less F.s γ).fast = F.s.fast from rfl, Pi.add_apply]
  rw [L.no, L.under.1.t]
  refine congrArg (· + _) (total_congr fun j hj => ?_)
  rw [held_less (L.entered W hC j hj), (J.off (List.mem_of_getElem? hC) j).sub _ h3 h4 h2]
include hG
theorem Flies.sum_eq (l : ∀ j ∈ (C.t.signers \ G.corrupt).erase F.a.party, s.Marked j F.a.transcript) (v : Vals) :
    (F.call false).all = ((F.less γ).call true).all + Brief.real ((F.less γ).call true) b' v := by
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨low, noted⟩ := J.batch C (List.mem_of_getElem? hC) S key K ht
  have last := L.last W hC l
  have can : Canon g false C key (F.call false) := L.canon W.tidy hC J.extra
  have facts := W.tidy.crowds.2 _ C hC
  have hot : ((F.less γ).call true).hot = (F.call false).hot := by
    rw [can.hot]
    exact funext₂ fun τ n => congrArg (fun v : Vals => (v (1 + n)).1) (L.totals_less W J hC (x := .noise τ) nofun nofun nofun nofun)
  have veil := veil_real low can (x' := (F.less γ).call true) rfl ⟨rfl, rfl, rfl, hot⟩
    (fun τ m => facts.2.2.2.2 τ (Option.isSome_iff_ne_none.2 m)) noted
    (fun h4 j hj => by rw [J.tables.2]; exact (J.keys _ _).2 ((last j hj).2 h4)) v
  have all : ((F.less γ).call true).all = ∑ j ∈ F.a.transcript.task.signers \ G.corrupt, (F.f.body (additiveShares F.a.transcript.task j
    ((less F.s γ).sharesOf F.a.own.1 j + vanishing F.a.transcript.task.committee j • F.s.fast.extra F.a.own.1))).sum := rfl
  rw [L.all W.tidy hC J.extra fun j hj => (last j hj).1, ← veil, all, L.sent, L.under.1.t, L.no, L.side.2, J.extra,
    all_gap (d := F.a.transcript) hG facts.2.1 ht low (fun j hj => (last j hj).1) can.three can.short.2]
  refine congrArg (· + _) (sum_congr rfl fun j hj => sum_alike (Alike.shares _ _ fun x h1 h2 => ?_))
  rw [Pi.zero_apply, smul_zero, add_zero, held_less (L.entered W hC j (sdiff_subset_sdiff (Task.keepers_old _) subset_rfl hj)),
    Pi.sub_apply, Pi.sub_apply, (L.held j).1, held_armed W.tidy hC (last j hj).1 x h1 h2]
omit hG
theorem Flies.note (v : Vals) : let c := (F.less γ).call true; let N := c.true' + Brief.real c b' v; let d := F.a.transcript
    (C.at d = 3 → ∀ τ ∈ C.ts d, ∀ n < 1536, (N (1536 * (C.ts d).idxOf τ + n)).2 = imaged (C.pool g key).A τ C.tot n) ∧
    (C.at d = 4 → ∀ τ ∈ C.live' g d key, (N ((C.live' g d key).idxOf τ)).1 =
      testShare C.t (C.pool g key).maskedKey ((C.c' g d key τ).getD 0) τ C.tot) := by
  intro c N d
  have tot {x : Output} (h1 : x ≠ .wideMask) (h2 : x ≠ .part) (h3 : x ≠ .macKeys) (h4 : x ≠ .pad) :
      update ((less F.s γ).secrets (lower γ F.a)) .part 0 x = C.tot x := (update_of_ne h2 ..).trans (L.totals_less W J hC h1 h2 h3 h4)
  have e : c.true' = (F.f.body (update ((less F.s γ).secrets (lower γ F.a)) .part 0)).sum := rfl
  have st : c.step = F.f.step := rfl
  rw [L.sent] at e st
  have get {l : List ℕ} {τ} (m : τ ∈ l) : l[l.idxOf τ]? = some τ := List.getElem?_idxOf m
  refine ⟨fun n τ m k hk => ?_, fun n τ m => ?_⟩ <;> simp only [Crowd.briefSent, show C.at F.a.transcript = _ from n] at e st
  · have : Brief.real c b' v = 0 := by rw [Brief.real, st]; rfl
    show (c.true' _).2 + (Brief.real c b' v _).2 = _
    rw [this, e, Pi.zero_apply, Prod.snd_zero, add_zero]
    refine (rows_two (0, 1536) _ (get m) hk).trans ?_
    exact congrArg (fun y : Vals => (y k).2) (fieldW_congr _ τ (tot nofun nofun nofun nofun))
  · have : (Brief.real c b' v ((C.live' g d key).idxOf τ)).1 = 0 := by
      rw [Brief.real, st]; exact if_neg (by simp)
    show (c.true' _).1 + (Brief.real c b' v _).1 = _
    rw [this, e, add_zero]
    have := rows_one (1, 8) (fieldGv C.t (C.pool g key).maskedKey (C.c' g d key) (C.ts d) (C.rep d 4).sum
      (update ((less F.s γ).secrets (lower γ F.a)) .part 0)) (get m) one_pos
    rw [one_mul, add_zero] at this
    refine this.trans ((add_zero _).trans (gvPoint_congr _ _ _ τ ?_))
    exact ⟨tot nofun nofun nofun nofun, tot nofun nofun nofun nofun, tot nofun nofun nofun nofun, tot nofun nofun nofun nofun⟩
omit W J hC L

def message (c : Brief.Call G) (b : Box G) (u v : Vals) : Vals :=
  if b.Last c then c.all + v - ∑ j ∈ (Brief.honest c.dg).erase c.seat, (b.pads c.dg).getD 0 j else u
theorem sends_eq (c : Brief.Call G) (b : Box G) (u v : Vals) : b.sends c u v = (some (c.shown (message c b u v + c.named)),
    ⟨update b.pads c.dg (some (update ((b.pads c.dg).getD 0) c.seat (message c b u v))),
      update b.marks c.seat (update (b.marks c.seat) c.dg (some (message c b u v + c.named))),
      if b.Last c then update b.notes c.dg (c.true' + v) else b.notes, b.guards⟩) := rfl
theorem sending : Sending := by
  intro G g w s ds p γ b b' y F hG W J hF
  obtain ⟨C, hC', key, L⟩ := flights G g w s ds y F hG W hF
  have hC : (w.crowds ds)[C.no]? = some C := L.no ▸ hC'
  obtain ⟨fl, grow⟩ := flight_less (γ := γ) W hF
  refine ⟨fl, heard_less F, fun Φ Φ' rel => ?_⟩
  have J₁ := J.grow grow
  let c := F.call false; let c' := (F.less γ).call true
  have last : b'.last c' = b.last c := by rw [Box.last, J.tables.2]; rfl
  have Last : b'.Last c' ↔ b.Last c := by rw [Box.Last, J.tables.2]; rfl
  show avg (if c.holds (b.last c) then _ else _) _ ≤ avg (if c.holds (b'.last c') then _ else _) _
  rw [last]
  split_ifs with h
  swap
  · refine (Up.mean_pure' ..).trans_le ((rel none b b' ?_).trans_eq (Up.mean_pure' ..).symm)
    refine J₁.landed L.run J.tables (fun j d => ?_) rfl fun C hC S key K ht => (J.batch C hC S key K ht).2
    rw [marked, if_neg (not_or.2 ⟨nofun, fun e => h (e _)⟩)]
    exact J₁.keys j d
  rw [Up.mean_map, Up.mean_map]
  refine Up.mean_mono _ fun u _ => ?_
  have t := L.under.1.t
  have marks (l : b.Last c) : ∀ j ∈ (C.t.signers \ G.corrupt).erase F.a.party, s.Marked j F.a.transcript := fun j hj =>
    (J.keys _ _).1 (l j (by rw [← t] at hj; exact hj))
  have same : message c' b' (nth u) (Brief.real c' b' (nth u)) = message c b (nth u) 0 := by
    refine if_ctx_congr Last (fun l => ?_) fun _ => rfl
    rw [add_zero, L.sum_eq hG W J hC (marks l) (nth u), J.tables.1]; rfl
  show Φ (b.sends c (nth u) 0) ≤ Φ' (b'.sends c' (nth u) (Brief.real c' b' (nth u)))
  rw [sends_eq, sends_eq, same, J.tables.1, J.tables.2]
  refine rel _ _ _ (J₁.landed L.run ⟨rfl, rfl⟩ (fun j d => ?_) rfl fun C₁ hC₁ S key₁ K ht d u₁ sh all => ?_)
  · rw [marked, if_pos (Or.inl (Option.isSome_some ..))]
    show (update b.marks F.a.party (update (b.marks F.a.party) F.a.transcript _) j d).isSome ↔ (j, d) ∈ (F.a.party, F.a.transcript) :: _
    rw [List.mem_cons, Prod.mk.injEq, ← show _ ↔ _ ∈ List.map _ F.s.fast.marks from J₁.keys j d]
    by_cases e : j = F.a.party
    · subst e
      by_cases e' : d = F.a.transcript
      · subst e'; simp
      · simp [e']
    · simp [e]
  by_cases e : d = F.a.transcript
  · subst e
    obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_get hC₁) hC u₁ L.under.1
    obtain ⟨S', K', ht'⟩ := L.batch
    obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
    have l : b'.Last c' := fun j hj => by
      have := all j (by rw [← t]; exact mem_of_mem_erase hj)
      dsimp only at this
      rwa [update_of_ne (ne_of_mem_erase hj), ← J.tables.2] at this
    simp only [if_pos l, show c'.dg = F.a.transcript from rfl, update_self]
    exact L.note W J hC (nth u)
  · have := (J.batch C₁ hC₁ S key₁ K ht).2 d u₁ sh fun j hj => by
      have := all j hj
      dsimp only at this
      rw [J.tables.2]
      by_cases e' : j = c'.seat
      · subst e'; rwa [update_self, update_of_ne (show d ≠ c'.dg from e)] at this
      · rwa [update_of_ne e'] at this
    dsimp only
    split_ifs
    · simpa only [update_of_ne (show d ≠ c'.dg from e)] using this
    · exact this
end MoulinHelped.Adaptive.Gap
