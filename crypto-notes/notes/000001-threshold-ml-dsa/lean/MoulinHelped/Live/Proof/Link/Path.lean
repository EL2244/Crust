import MoulinHelped.Live.Proof.Link.Brief
open MoulinMajority
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {t : Task G} {i : Party G}

theorem at_ans (x : Ask) : x.at g = x.ans g := by
  have pure_inj {γ : Type} {a b : γ} (h : (PMF.pure a : PMF γ) = PMF.pure b) : a = b :=
    (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine pure_inj ((fixed_eval g (noDraw_code x)).symm.trans ?_)
  cases x with
  | offsets r A mu wt =>
    have e : fixed g (each 32 fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset r hash A mu)) =
        PMF.pure fun τ : Fin 32 => (wt τ).bind (Up.Table.pick g r A mu) :=
      Up.fixed_each_pure g fun τ => by
        cases wt τ with
        | none => rfl
        | some x => exact Up.fixed_steer g _ A _ x
    rw [Ask.code, fixed_map, e, PMF.pure_map]
    exact congrArg _ (funext fun τ => by simp only [Ask.ans, dite_eq_ite])
  | _ => rfl
theorem fit_same {s : Finset (Party G)} {f} {l l' : Party G → Vals} (h : ∀ j ∈ s, l j = l' j) : fit G.point s f l = fit G.point s f l' := by
  have : (fun c => ∀ j ∈ s, l j = curve f c (G.point j)) = fun c => ∀ j ∈ s, l' j = curve f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j m => by rw [h j m])
  let F (p : (ℕ → Vals) → Prop) : Option (ℕ → Vals) := if h : ∃ c, p c then some h.choose else none
  exact congrArg F this

variable {l : List (RoundSeen G)} {b : Option β} {full : Bool} (hi : i ∈ t.parties)
include hi
theorem path_list {x st} {K : (ℕ → Vals) → PostCommit G β}
    (h : Path g t i (.send (listFlight t i x st) fun _ l => (fit G.point t.parties t.f l).elim .fail K) l b full) :
    ∃ sn l' f, l = sn :: l' ∧ fit G.point t.parties t.f (fun j => (sn.messages j).entry j) = some f ∧ sn.fitted = some f ∧ Path g t i (K f) l' b full := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rcases l with _ | ⟨sn, l⟩
  · exact h.elim
  obtain ⟨f, h1, h2⟩ := h
  rw [if_neg (by exact ne)] at h2
  obtain ⟨⟨a, hv⟩, h2, h3⟩ := h2
  have e : fit G.point t.parties t.f (fun j => (sn.messages j).entry j) = some f := by
    rw [tested, if_pos (.inl (by simp [listFlight, hi]))] at h1
    exact (fit_same fun j _ => by simp [shownAt, listFlight, ne]).trans h1
  refine ⟨sn, l, f, rfl, e, by simpa [listFlight, hi] using h2, ?_⟩
  have : fit G.point t.parties t.f (hubEntries (listFlight t i x st) sn.view i) = some f :=
    (fit_same fun j hj => by simp [hubEntries, listFlight, hv, formReply, hj]).trans e
  simpa only [this, Option.elim] using h3
theorem path_spread {n x st} {K : Vals × Vals → PostCommit G β} (h : Path g t i (openBatched t i n x 0 st >>= K) l b full) :
    ∃ s₁ s₂ l' f c, l = s₁ :: s₂ :: l' ∧ fit G.point t.parties t.f (fun j => (s₁.messages j).toCoordinator) = some f ∧ s₁.fitted = some f ∧
      fit G.point t.parties t.f (fun j => (s₂.messages j).entry j) = some c ∧ Path g t i (K (restOf t n c)) l' b full := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rw [spread_bind] at h
  rcases l with _ | ⟨sn, l⟩
  · exact h.elim
  obtain ⟨f, h1, h2⟩ := h
  rw [if_neg (by exact ne)] at h2
  obtain ⟨⟨a, hv⟩, h2, h3⟩ := h2
  have e : fit G.point t.parties t.f (fun j => (sn.messages j).toCoordinator) = some f := h1
  obtain ⟨c, hc⟩ : ∃ c, fit G.point t.parties t.f (hubEntries (spreadFlight t n x st) sn.view i) = some c :=
    fit_of_curve (c := fun m => codeword t.f (f m) (G.point i)) fun j hj => by
      rw [hv]; exact (congrArg (codeword t.f · _) (fit_spec e j hj)).trans (map_curve (symbolsL _ _) ..)
  simp only [hc, Option.elim] at h3
  obtain ⟨s₂, l', c', rfl, h4, -, h5⟩ := path_list hi h3
  exact ⟨sn, s₂, l', f, c', rfl, e, h2, h4, h5⟩
def images (t : Task G) (A : Mat) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) (τ : ℕ) : Option (Vec 6 Fq) :=
  (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k
theorem path_load {key word told p} (h : Path g t i (openMaskedKey t i key word told) l (some p) full) :
    l.length = 3 ∧ full = false ∧ p.key = key ∧ p.A = g (.a key.rho) ∧ p.image = images t p.A word told := by
  rw [loading_eq] at h
  obtain ⟨s₁, s₂, l', f, c, rfl, -, -, -, e, h1, h2⟩ := path_spread hi h
  cases e
  exact ⟨by simp [h1], h2, rfl, rfl, rfl⟩
def liveOn (g : Oracles) (t : Task G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (w : Vals) : List ℕ :=
  ts.filter fun τ => ((Ask.offsets t.row p.A (Up.Table.mu g (p.key.pk p.A) m) (tildes p ts w)).ans g τ).map (·.c) ≠ none
theorem path_sign {p ts m} {b : Option Unit} (h : Path g t i (signing t i p ts m) l b full) : ∃ s₀ s₁ s₂ l' f₁ c₂, l = s₀ :: s₁ :: s₂ :: l' ∧
    fit G.point t.parties t.f (fun j => (s₁.messages j).toCoordinator) = some f₁ ∧ s₁.fitted = some f₁ ∧
    fit G.point t.parties t.f (fun j => (s₂.messages j).entry j) = some c₂ ∧ let live := liveOn g t p ts m (restOf t (0, 1536 * ts.length) c₂).1
    (live = [] ∧ full = false ∧ l'.length = 1) ∨ ∃ s₃ s₄ l'' f₄, l' = s₃ :: s₄ :: l'' ∧
      fit G.point t.parties t.f (fun j => (s₄.messages j).entry j) = some f₄ ∧ s₄.fitted = some f₄ ∧
      (((live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) = [] ∧ full = false ∧ l''.length = 1) ∨
        ∃ s₅ f₅, l'' = [s₅] ∧ full = true ∧ fit G.point t.parties t.f (fun j => (s₅.messages j).toCoordinator) = some f₅ ∧ s₅.fitted = some f₅) := by
  have ne : t.parties ≠ ∅ := Nonempty.ne_empty ⟨i, hi⟩
  rw [signing_eq, Path, at_ans] at h
  rcases l with _ | ⟨s₀, l⟩
  · exact h.elim
  obtain ⟨f, -, h⟩ := h
  rw [if_neg (by exact ne)] at h
  obtain ⟨s₁, s₂, l', f₁, c₂, rfl, h1, h2, h3, h⟩ := path_spread hi h.2.2
  refine ⟨s₀, s₁, s₂, l', f₁, c₂, rfl, h1, h2, h3, ?_⟩
  intro live
  change Path g t i (require (_ ≠ []) >>= fun _ => _) _ _ _ at h
  rw [at_ans] at h
  change Path g t i (require (live ≠ []) >>= fun _ => openChecked t i _ _ >>= signAcc t i _ live) _ _ _ at h
  by_cases e : live = []
  · rw [require, if_neg (not_not.2 e)] at h
    exact .inl ⟨e, h.2.2, h.2.1⟩
  rw [require, if_pos e] at h
  change Path g t i (openChecked t i _ _ >>= signAcc t i _ live) _ _ _ at h
  rw [opened_bind] at h
  obtain ⟨s₃, l₃, f₃, rfl, -, -, h⟩ := path_list hi h
  rw [signAcc, opened_bind] at h
  obtain ⟨s₄, l₄, f₄, rfl, h4, h5, h⟩ := path_list hi h
  refine .inr ⟨s₃, s₄, l₄, f₄, rfl, h4, h5, ?_⟩
  change Path g t i (require ((live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) ≠ []) >>= fun _ => .send _ _) _ _ _ at h
  by_cases e : (live.filter fun τ => (f₄ 0 (live.idxOf τ)).1 = 1) = []
  · rw [require, if_neg (not_not.2 e)] at h
    exact .inl ⟨e, h.2.2, h.2.1⟩
  rw [require, if_pos e] at h
  rcases l₄ with _ | ⟨s₅, l₅⟩
  · exact h.elim
  obtain ⟨f₅, h6, h⟩ := h
  rw [if_pos rfl] at h
  obtain ⟨rfl, -, h7, h8⟩ := h
  exact .inr ⟨s₅, f₅, rfl, h7, by rw [tested, if_pos (.inr rfl)] at h6; exact (fit_same fun j _ => (if_pos (.inr rfl)).symm).trans h6, h8⟩
omit hi
def chOn (g : Oracles) (t : Task G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (w : Vals) (τ : ℕ) : Option Shared.Gauss.Chal :=
  ((Ask.offsets t.row p.A (Up.Table.mu g (p.key.pk p.A) m) (tildes p ts w)).ans g τ).map (·.c)
theorem path_short {p ts m hub} (h : PathS g hub (fastSigning t i p ts m) l full) : ∃ s₀ l', l = s₀ :: l' ∧
    s₀.fitted = some (fun _ => ((sentW (G := G) p.A ts (p.on ts)).body hub).sum) ∧ let w := s₀.view.broadcast.sum; let c := chOn g t p ts m w; let lv := liveOn g t p ts m w
    (l' = [] ∧ full = false ∧ lv = []) ∨ ∃ s₁ s₂ s₃, l' = [s₁, s₂, s₃] ∧ full = true ∧
      s₁.fitted = some (fun _ => ((sentGv t p.maskedKey c ts lv w).body hub).sum) ∧ s₂.fitted = some (fun _ => ((sentAcc t i c lv s₁.view.broadcast.sum).body hub).sum) ∧
      s₃.fitted = some fun _ => ((sentShut t i c lv s₁.view.broadcast.sum s₂.view.broadcast.sum).body hub).sum := by
  rw [short_eq, PathS, at_ans] at h
  rcases l with _ | ⟨s₀, l⟩
  · exact h.elim
  rw [PathS, if_neg (by simp [sentW, briefSent]), shortGv, PathS, at_ans] at h
  refine ⟨s₀, l, rfl, h.1, ?_⟩
  replace h := h.2
  change PathS g hub (if liveOn g t p ts m s₀.view.broadcast.sum ≠ [] then _ else _) l full at h
  by_cases e : liveOn g t p ts m s₀.view.broadcast.sum = []
  · rw [if_neg (not_not.2 e)] at h
    exact .inl ⟨h.1, h.2, e⟩
  rw [if_pos e] at h
  rcases l with _ | ⟨s₁, l⟩
  · exact h.elim
  rw [PathS, if_neg (by simp [sentGv, briefSent]), shortAcc] at h
  rcases l with _ | ⟨s₂, l⟩
  · exact h.2.elim
  rw [PathS, if_neg (by simp [sentAcc, briefSent]), shortShut] at h
  rcases l with _ | ⟨s₃, l⟩
  · exact h.2.2.elim
  rw [PathS, if_pos (by simp [sentShut, briefSent])] at h
  exact .inr ⟨s₁, s₂, s₃, by rw [h.2.2.2.1], h.2.2.2.2, h.1, h.2.1, h.2.2.1⟩

variable {w : World G} {s : State G} {ds : List (Due G)} {h : RoundLog G} {κ : PrepResult G} {I : SessionId G} {no : ℕ} {j : Party G}
def dOn (t : Task G) (h : RoundLog G) (l : List (Broadcast G)) : Transcript G := ⟨t, l ++ (h.rounds.map (·.2.broadcast)).reverse⟩
theorem numbered_eq (hw : w.Sane Task.plan) {no'} (h₁ : Numbered I no w) (h₂ : Numbered I no' w) : no = no' :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 h₁).1 hw.passed.1).1 (h₁.trans h₂.symm)
theorem crowd_at (hG : G.Ok) (W : Well w g s ds) (h0 : t.slots = 0) (th : Through t h κ j w) (hI : (dOn t h []).sid = some I) (hn : Numbered I no w) :
    ∃ D, ds[no]? = some D ∧ let C := Up.crowdOf w no D; (w.crowds ds)[no]? = some C ∧ C.t = t ∧ C.told = κ.revealed ∧
      C.len = h.rounds.length ∧ ∀ l, C.Under (dOn t h l) ∧ C.at (dOn t h l) = l.length := by
  obtain ⟨c, a, ha, -, da, -, ka, -⟩ := th
  obtain ⟨no', D, x, hD, hp, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes (List.mem_of_getElem? ha) ka (da ▸ hI)
  obtain rfl : no = no' := numbered_eq W.sane hn (by rw [Numbered, List.getElem?_map, hp]; rfl)
  have bt : D.base.task = t := by rw [← up, da]; rfl
  have ba : D.base.afterCommit = D.base := Transcript.after_plain (bt ▸ h0)
  have ln : (Up.crowdOf w no D).len = h.rounds.length := by
    show D.base.afterCommit.past.length + 1 = _
    rw [ba, ← len, da]; simp
  refine ⟨D, hD, by rw [Up.crowds_get, hD]; rfl, by show D.base.afterCommit.task = t; rw [ba, bt], (congrArg Entry.revealed en).symm, ln, fun l =>
    ⟨⟨by simp [ln, dOn], ?_⟩, by simp [Crowd.at, ln, dOn]⟩⟩
  show _ = D.base.afterCommit
  have l1 : D.base.past.length = h.rounds.length - 1 := by rw [da] at len; simp at len; omega
  have l2 : 1 ≤ h.rounds.length := by rw [da] at len; simp at len; omega
  rw [ba, ← up, ln, da, l1]
  simp only [Transcript.upto, dOn, List.length_append, List.length_reverse, List.length_map]
  rw [show l.length + h.rounds.length - (h.rounds.length - 1) = l.length + (h.rounds.length - (h.rounds.length - 1)) by omega, List.drop_append]
  simp
theorem head_five {C : Crowd G} {S key K d f k} (ht : C.t = .batch S key K) (h : (C.flow g i d).head g = .send f k) (h5 : C.at d = 5) :
    f = restSent C.t i (0, 1536 * (C.ts d).length) (codeword C.t.f (C.w g d key) (G.point i)) 0 := by
  have D := Crowd.does g C i d
  rw [h] at D
  generalize (C.flow g i d).asks g = l at D
  generalize e : PartySteps.send f k = P at D
  cases D <;> (try cases e) <;> rename_i h1 <;> first
    | (rename_i h2; cases h2.symm.trans ht; done)
    | (rename_i h2 _; exact absurd (by rw [ht]) h2)
    | (rename_i h2 _ _; exact absurd (by rw [ht]) h2)
    | (rename_i h2 _ _; cases h2.symm.trans ht; done)
    | (rename_i h2; cases h2.symm.trans ht; first | rfl | omega)
    | (rename_i h2 h3; cases h2.symm.trans ht; omega)
variable (g t) in
def TrueIn (C : Crowd G) (key : KeyInfo) (d : Transcript G) (l : List (RoundSeen G)) : Prop :=
  (∀ sn ∈ l[2]?, ∀ j ∈ t.parties \ G.corrupt, (sn.messages j).entry j =
    cat (blocks t (0, 1536 * (C.ts d).length)) (codeword t.f (C.w g d key) (G.point j)) 0) ∧
  ∀ sn ∈ l[4]?, ∃ E : Party G → OutputShares, (∀ x, x ≠ .wideMask → x ≠ .part → secretOf t.parties t.f E x = C.tot x) ∧ ∀ j ∈ t.parties \ G.corrupt,
    (sn.messages j).entry j = accPoints t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key)) (E j)
variable (t) in
def Snap (I : SessionId G) (key : KeyInfo) (d : Transcript G) (l : List (RoundSeen G)) (z : St (Mid G g)) : Prop := z.2.2 = false →
  ∃ no C, Numbered I no z.1 ∧ TrueIn g t C key d l ∧ InvM g (fun s cs => Correct.Logged g s cs ∧ cs[no]? = some C) z
theorem snap_stays (hG : G.Ok) (key d l) : Stays g (Snap t I key d l) := fun x z hz r hr => ⟨reached_steadyM x z hz.1 r hr, fun un => by
  obtain ⟨no, C, h1, h2, h3⟩ := hz.2 (by_contra fun e => nomatch un.symm.trans (mid_lost_stays x z (by simpa using e) r hr))
  exact ⟨no, C, h1.grows (grows_step hG (planned G hG) (midCore hG hz.1).1 hr).passed, h2, invM_steps hG (steps_crowd no C) x z h3 r hr⟩⟩
theorem snap_of (hG : G.Ok) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (h0 : t.slots = 0) (hI : (dOn t h []).sid = some I)
    {l₀ : List (Broadcast G)} (three : l₀.length = 3) {l : List (RoundSeen G)} {m} {z : St (Mid G g)} {c : Party G → ℕ} (hz : Reached z)
    (th : ∀ j ∈ t.parties \ G.corrupt, Through t h κ j z.1) (at' : ∀ j ∈ t.parties \ G.corrupt, At I (dAt (dOn t h l₀) l.dropLast) (some (⊤, logs l j)) j (c j) m z) :
    Snap t I key (dOn t h l₀) l z := fun un => by
  obtain ⟨ds, W, L⟩ := invM hG logged_carriedM hz un
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨no, hn, -⟩ := at' j₀ hj₀
  obtain ⟨D, -, hC, ct, -, ln, un'⟩ := crowd_at hG W h0 (th j₀ hj₀) hI hn
  set C := Up.crowdOf z.1 no D
  refine ⟨no, C, hn, ?_, fun _ => ⟨ds, W, L, hC⟩⟩
  have one (j) (hj : j ∈ t.parties \ G.corrupt) : ∃ o : OutputShares, (∀ x, x ≠ .wideMask → x ≠ .part → o x = C.E j x) ∧ ∀ e sn, l[e]? = some sn → ∃ d f k,
      C.at d = 3 + e ∧ C.rep d 3 = C.rep (dOn t h l₀) 3 ∧ (C.flow g j d).head g = .send f k ∧ sn.messages j = f.body o := by
    obtain ⟨no', hn', -, a, ha, rfl, own, da, hl⟩ := at' j hj
    obtain ⟨wt, lg, -⟩ := hl _ rfl
    have hC' : (z.1.crowds ds)[a.own.1]? = some C := by rw [own, numbered_eq W.sane hn' hn]; exact hC
    obtain ⟨u, hu⟩ := (Correct.fine_of W.tidy (List.mem_of_getElem? ha) hC').own
    refine ⟨a.own.2, fun x hx hp => by
      rw [hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns]; split_ifs; exacts [Function.update_of_ne hp .., rfl], fun e sn he => ?_⟩
    have lt := (List.getElem?_eq_some_iff.1 he).1
    have len : a.log.length = l.length := by simpa [logs] using congrArg List.length lg
    obtain ⟨y, hy⟩ : ∃ y, a.log[l.length - 1 - e]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨-, k, h2, h3⟩ := L a (List.mem_of_getElem? ha) C hC' wt _ y hy
    have dl : a.transcript.past.length = l.length - 1 + 3 + h.rounds.length := by simp [da, dAt, dOn, three]; omega
    have dd : a.transcript = dOn t h ((l.dropLast.map (·.view.broadcast)).reverse ++ l₀) := by simp [da, dAt, dOn]
    have at₀ : C.at a.transcript = l.length - 1 + 3 := by rw [dd, (un' _).2]; simp [three]
    rw [show a.transcript.past.length - (l.length - 1 - e + 0) = C.len + (3 + e) by omega] at h2
    refine ⟨_, y.1, k, Crowd.at_upto (by omega), ?_, h2, ?_⟩
    · rw [Crowd.rep, Crowd.rep, Transcript.reply_upto _ (by omega), ← Transcript.reply_upto a.transcript (n := C.len + 3) (by omega)]
      congr 1
      rw [dd, ln]
      simp only [Transcript.upto, dOn, List.append_assoc]
      rw [List.drop_left' (by simp [three]; omega)]
    · have : (a.log.map (·.2))[l.length - 1 - e]? = some (sn.messages a.party) := by
        rw [lg, logs, List.getElem?_reverse (by simp; omega), List.getElem?_map]
        simp only [List.length_map]
        rw [show l.length - 1 - (l.length - 1 - e) = e by omega, he]; rfl
      rw [List.getElem?_map, hy] at this
      exact (Option.some.inj this).symm.trans h3
  choose! E hE hF using one
  have cb : C.t = .batch S key K := ct.trans ht
  refine ⟨fun sn hs j hj => ?_, fun sn hs => ⟨E, fun x hx hp => by rw [Crowd.tot, ct]; exact total_congr fun j hj => hE j hj x hx hp, fun j hj => ?_⟩⟩
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 2 sn hs
    rw [h4, head_five cb h3 h1, Crowd.ts_congr h2, Crowd.w_congr g key h2, ct]
    exact if_pos (mem_sdiff.1 hj).1
  · obtain ⟨d, f, k, h1, h2, h3, h4⟩ := hF j hj 4 sn hs
    obtain ⟨st, e⟩ := (Correct.batch_head cb h3).2.2.2.1 h1
    rw [h4, e, Crowd.live_congr g key h2, Crowd.gv_congr g key h2, ct]
    exact if_pos (mem_sdiff.1 hj).1
end MoulinHelped.Live
