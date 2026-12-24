-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapCalmAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmSettle
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_pure)
open MoulinHelped.Adaptive.Brief (Box)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Box G}
  {C : Crowd G} {a : OnlineRun G} {c : ℕ} {cs : List (Crowd G)}

def Flying.low (γ : Shift G) (F : Flying G) : Flying G := { F with a := lower γ F.a, s := less F.s γ }
theorem calm_flying_less (x : MoulinMajority.Vals) {P : PostCommit G Unit} (h : ∀ key share, Ask.store key share ∉ P.asks g) :
    flying g c (lower γ a) x P (less s γ) = (flying g c a x P s).map (Flying.low γ) (less · γ) := by
  have e : (less s γ).called g (lower γ a) P = less (s.called g a P) γ := less_calls _ _ fun key share m => absurd m (h key share)
  unfold flying; rw [e]; cases P.head g <;> rfl
theorem briefOf_less (c ts msg x) : briefOf g (less s γ) c ts msg x = (briefOf g s c ts msg x).map (Flying.low γ) (less · γ) := by
  unfold briefOf
  rcases ha : s.runs[c]? with _ | a
  · rw [less_none ha]; rfl
  rw [less_at ha]
  show (match a.result with | some (some pool) => _ | _ => _) = Sum.map _ _ (match a.result with | some (some pool) => _ | _ => _)
  rcases a.result with _ | _ | pool
  · rfl
  · rfl
  show (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _) = Sum.map _ _ (if _ then _ else _)
  split_ifs
  · have e : (less s γ).briefed c (lower γ a) pool ts msg = less (s.briefed c a pool ts msg) γ := by
      simp only [State.briefed, less, List.map_append, List.map_set]; rfl
    rw [e, less_size]
    exact calm_flying_less (a := a.short ts msg) x fun key share => by rw [short_eq]; simp [PartySteps.asks]
  · rfl
theorem forms_store {j d k} (h : C.Forms g j d k) (r l key share) : Ask.store key share ∉ (k r l).asks g := by
  obtain ⟨-, S, key', K, -, h⟩ := h
  unfold Crowd.brief at h
  split at h
  · rw [short_eq] at h
    obtain ⟨-, rfl⟩ := PartySteps.send.inj h
    show _ ∉ _ :: PartySteps.asks g (if _ then _ else _)
    split_ifs <;> simp [PartySteps.asks]
  · change PartySteps.head g (if _ then _ else _) = _ at h
    split_ifs at h
    · obtain ⟨-, rfl⟩ := PartySteps.send.inj h
      exact List.not_mem_nil
    · cases h
  · obtain ⟨-, rfl⟩ := PartySteps.send.inj h; exact List.not_mem_nil
  · obtain ⟨-, rfl⟩ := PartySteps.send.inj h; exact List.not_mem_nil
  · cases h
theorem calm_mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x : α} {y : β} (h : l.lookup x = some y) : (x, y) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp
theorem onwardOf_less (H : s.Shorts g cs) (c r x) :
    onwardOf g (less s γ) c r x = (onwardOf g s c r x).map (Flying.low γ) (less · γ) := by
  unfold onwardOf
  rcases ha : s.runs[c]? with _ | a
  · rw [less_none ha]; rfl
  rw [less_at ha, show (less s γ).fast = s.fast from rfl]
  rcases hk : s.fast.waits.lookup c with _ | k
  · rfl
  obtain ⟨_, -, C, -, f, -⟩ := H.waits c k (calm_mem_of_lookup hk)
  have e : (less s γ).onward c (lower γ a) r = less (s.onward c a r) γ := by simp only [State.onward, less, List.map_set]; rfl
  dsimp only
  rw [e]
  exact calm_flying_less (a := a.on r) x (forms_store f r 0)
theorem flightOf_less (H : s.Shorts g cs) (y : OnlineMove G) : flightOf g (less s γ) y = (flightOf g s y).map (Flying.low γ) := by
  cases y with
  | fastSign c ts msg x => simp only [flightOf, briefOf_less, Sum.getLeft?_map]
  | fastNext c r x => simp only [flightOf, onwardOf_less H, Sum.getLeft?_map]
  | _ => rfl
theorem grows_flying {x P s'} (h : flying g c a x P s = .inr s') : Grows s s' := by
  have : Grows s (s.called g a P) := grows_same (called_runs ..) (by rw [State.called, calls_side]; exact ⟨rfl, rfl⟩)
  unfold flying at h
  split at h
  · cases h
  · exact Sum.inr.inj h ▸ this
theorem grows_briefOf {c ts msg x s'} (h : briefOf g s c ts msg x = .inr s') : Grows s s' := by
  unfold briefOf at h
  split at h
  · rename_i a ha
    split at h
    · rename_i pool hk
      split_ifs at h
      · exact (grows_set (s' := s.briefed c a pool ts msg) (a' := a.left pool ts) (l := [a.short ts msg]) ha rfl rfl ⟨fun _ => ⟨_, hk⟩, fun _ => ⟨_, rfl⟩⟩
          (by simp [OnlineRun.short]) rfl ⟨rfl, rfl⟩).trans (grows_flying h)
      · exact Sum.inr.inj h ▸ .refl s
    · exact Sum.inr.inj h ▸ .refl s
  · exact Sum.inr.inj h ▸ .refl s
theorem grows_onwardOf {c r x s'} (h : onwardOf g s c r x = .inr s') : Grows s s' := by
  unfold onwardOf at h
  split at h
  · rename_i a k ha _
    exact (grows_set (s' := s.onward c a r) (a' := a.on r) (l := []) ha rfl rfl .rfl nofun (List.append_nil _).symm ⟨rfl, rfl⟩).trans (grows_flying h)
  · exact Sum.inr.inj h ▸ .refl s

theorem apart_at (Y : s.Tidy g cs) {n m : ℕ} {x y : OnlineRun G} (hx : s.runs[n]? = some x) (hy : s.runs[m]? = some y) (ne : n ≠ m) (e : x.party = y.party)
    (e' : x.own.1 = y.own.1) (hC : cs[x.own.1]? = some C) : C.Wave x.transcript ∨ C.Wave y.transcript := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact (List.pairwise_iff_getElem.1 Y.apart n m h1 h2 lt e e' C hC).1
  · exact (List.pairwise_iff_getElem.1 Y.apart m n h2 h1 lt e.symm e'.symm C (e' ▸ hC)).1.symm
theorem fine_at (Y : s.Tidy g cs) (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) : s.Fine g C a := by
  obtain ⟨C', h, F⟩ := Y.runs a ha
  exact Option.some.inj (Eq.trans (Eq.symm h) hC) ▸ F
theorem alone (Y : s.Tidy g cs) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (hw : ¬ C.Wave a.transcript)
    (hk : ∀ q, a.result ≠ some (some q)) {n : ℕ} {x : OnlineRun G} (hx : s.runs[n]? = some x) (e : x.party = a.party) (e' : x.own.1 = a.own.1) : n = c := by
  by_contra ne
  have wx := (apart_at Y ha hx (Ne.symm ne) e.symm e'.symm hC).resolve_left hw
  obtain ⟨y, hy, h1, h2, q, h3⟩ := (fine_at Y (List.mem_of_getElem? hx) (e' ▸ hC)).born wx
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
  have nm : c ≠ m := fun z => hk q (Option.some.inj ((z ▸ ha).symm.trans hm) ▸ h3)
  have wy := (apart_at Y ha hm nm (h1.trans e).symm (h2.trans e').symm hC).resolve_left hw
  have := ((fine_at Y hy ((h2.trans e') ▸ hC)).kept q h3).2.1
  have := wy.2
  omega
theorem waits_of_take {T ap r q y} (h : a.take T ap r q = some y) : ∃ k, a.wait = some k := by
  rcases hw : a.wait with _ | k
  · simp [Run.take, hw] at h
  · exact ⟨k, rfl⟩

theorem calm_of (truth : Truth) : Calm := by
  intro G g w s ds p γ b b' y hG W T hf
  refine ⟨by rw [flightOf_less W.shorts, hf]; rfl, ?_⟩
  have stay {β : Type} {s' : State G} (h : Grows s s') (r : β) {x x' : PMF (β × State G)} (e : x = .pure (r, s'))
      (e' : x' = .pure (r, less s' γ)) : ∃ r s' γ', x = .pure (r, s') ∧ x' = .pure (r, less s' γ') ∧ Tied g w s' ds p γ' b b' :=
    ⟨r, s', γ, e, e', T.grow h⟩
  cases y with
  | ora z => exact stay (.refl s) _ rfl rfl
  | peek c r =>
    exact stay (.refl s) _ (fixed_peek ..) ((fixed_peek ..).trans (by
      rw [peeked_eq (s := s) (s' := less s γ) (by simp only [less, List.getElem?_map, Option.isSome_map]) rfl]))
  | look =>
    refine stay (.refl s) _ rfl (congrArg (fun l => PMF.pure ((s.tags, l, _), less s γ)) ?_)
    simp only [less, List.map_map]; rfl
  | fastSign c ts msg x =>
    rw [brief_lands, brief_lands, briefOf_less]
    rcases e : briefOf g s c ts msg x with F | s'
    · simp only [flightOf, e] at hf; cases hf
    · exact stay (grows_briefOf e) _ rfl rfl
  | fastNext c r x =>
    rw [onward_lands, onward_lands, onwardOf_less W.shorts]
    rcases e : onwardOf g s c r x with F | s'
    · simp only [flightOf, e] at hf; cases hf
    · exact stay (grows_onwardOf e) _ rfl rfl
  | next c r q =>
    rw [answer_next, answer_next]
    rcases ha : s.runs[c]? with _ | a
    · rw [less_none ha]; exact stay (.refl s) _ rfl rfl
    rw [less_at ha]
    dsimp only
    rw [show (lower γ a).take (less s γ).tags (fun _ => False) r q = a.take s.tags (fun _ => False) r q from rfl]
    have put : (less s γ).put c ((lower γ a).took r) = less (s.put c (a.took r)) γ := by simp only [State.put, less, List.map_set]; rfl
    have gr : Grows s (s.put c (a.took r)) := grows_set (a' := a.took r) (l := []) ha rfl rfl .rfl nofun (List.append_nil _).symm ⟨rfl, rfl⟩
    rcases ht : a.take s.tags (fun _ => False) r q with _ | x | P
    · exact stay (.refl s) _ rfl rfl
    · dsimp only; rw [put]; exact stay gr _ rfl rfl
    dsimp only; rw [put]
    have hm := List.mem_of_getElem? ha
    obtain ⟨C, hC, F⟩ := W.tidy.runs a hm
    rcases (truth G g s _ hG W.tidy a hm C hC).1 r q P ht with rfl | ⟨rfl, re⟩
    · exact stay gr _ rfl rfl
    obtain ⟨k, hw⟩ := waits_of_take ht
    have hk : ∀ q, a.result ≠ some (some q) := fun q h => by have := (F.kept q h).2.2.1; rw [hw] at this; cases this
    have hn := (crowd_no hC).symm
    obtain ⟨γ', e, T'⟩ := settle_tied (a := a.took r) (T.grow gr) (hn ▸ hC) (put_get ha _) hn re.under re.seat hk fun _ h2 => by
      have nw : ¬ C.Wave a.transcript := fun v => by
        have := v.2; have := F.under.1.at_cons r; change C.at ⟨a.transcript.task, r :: a.transcript.past⟩ = 2 at h2; omega
      obtain ⟨u, hu⟩ := F.own
      rw [show C.owns g a = C.E a.party from if_neg (not_or.2 ⟨nw, fun ⟨q, h⟩ => hk q h⟩)] at hu
      refine ⟨⟨u, hu⟩, fun n x hx e e' => ?_⟩
      by_contra ne
      exact ne (alone W.tidy ha hC nw hk ((List.getElem?_set_ne (Ne.symm ne)).symm.trans hx) e (e'.trans hn.symm))
    exact ⟨_, _, γ', fixed_settle g _ _ _ (put_get ha _), (fixed_settle g _ _ _ (less_at (put_get ha _))).trans (congrArg _ e), T'⟩
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    rcases ha : s.runs[c]? with _ | a
    · rw [less_none ha]; exact stay (.refl s) _ rfl rfl
    rw [less_at ha]
    dsimp only
    rw [show (lower γ a).result = a.result from rfl]
    rcases hk : a.result with _ | _ | pool
    · exact stay (.refl s) _ rfl rfl
    · exact stay (.refl s) _ rfl rfl
    dsimp only
    by_cases ho : s.Opens a pool ts
    swap
    · rw [if_neg ho, if_neg (show ¬ (less s γ).Opens (lower γ a) pool ts from ho)]; exact stay (.refl s) _ rfl rfl
    rw [if_pos ho, if_pos (show (less s γ).Opens (lower γ a) pool ts from ho)]
    have hm := List.mem_of_getElem? ha
    obtain ⟨C, hC, F⟩ := W.tidy.runs a hm
    obtain ⟨e, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hk ho.1 ho.2.1 ho.2.2.1
    have hn := (crowd_no hC).symm
    have gr : Grows s (s.waved c a pool ts msg) := grows_set (a' := a.left pool ts) (l := [a.wave ts msg]) ha rfl rfl
      ⟨fun _ => ⟨_, hk⟩, fun _ => ⟨_, rfl⟩⟩ (by simp [OnlineRun.wave]) rfl ⟨rfl, rfl⟩
    obtain ⟨γ', e', T'⟩ := settle_tied (a := a.wave ts msg) (T.grow gr) (hn ▸ hC) (waved_get ..) hn re.under re.seat nofun
      fun _ h2 => absurd h2 (by show ¬ C.at ⟨_, _⟩ = 2; omega)
    have wv : (less s γ).waved c (lower γ a) pool ts msg = less (s.waved c a pool ts msg) γ := by
      simp only [State.waved, less, List.map_append, List.map_set]; rfl
    rw [show signing (lower γ a).transcript.task (lower γ a).party pool ts msg = signing a.transcript.task a.party pool ts msg from rfl, e, wv, less_size]
    exact ⟨_, _, γ', fixed_settle g _ _ _ (waved_get ..), (fixed_settle g _ _ _ (less_at (waved_get ..))).trans (congrArg _ e'), T'⟩
end MoulinHelped.Adaptive.Gap
