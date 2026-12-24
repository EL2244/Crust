import MoulinMajority.Proof.LinkActBase
import MoulinMajority.Proof.LinkKeepPut
noncomputable section
namespace MoulinMajority.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Keep.Act
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l : Link G}

namespace Act
theorem shaped_entry {O : Type} {t : Task G} {i tidy F} {m : Outgoing G O} {o f} (h : Shaped t i tidy F m) (u : tidy o)
    (e : F.find? Field.Tags = some f) (v : i ∈ f.senders t) (j) : (m.body o).entry j =
      if f matches .batched .. then cut (Form.span (f.piece t).1) ((m.body o).entry j) else cut (Form.span (f.entry t i)) ((m.body o).entry i) := by
  unfold Shaped at h; rw [e] at h
  have := h.2.2 o j u v; rw [h.2.1] at this
  cases f <;> exact this
theorem ok_does (x : Vault G) (n : ¬ IsEnc x := by rintro ⟨_, _, ⟨⟩⟩) : Ok k g (down x) s σ fun y s' σ' => s' = s ∧ Does k g x σ y σ' :=
  ok_down (fun _ _ d _ => ⟨rfl, d⟩) fun e => (n e).elim
theorem set_last {α : Type} (L : List α) (a b : α) : (L ++ [a]).set L.length b = L ++ [b] := by simp
theorem places_append (F : Firm k g s σ) (new : ∀ l' ∈ s.links, l'.runBelow ≠ l.runBelow) (c c' : ℕ) (a b : Link G)
    (u : (s.links ++ [l])[c]? = some a) (v : (s.links ++ [l])[c']? = some b) (w : a.runBelow = b.runBelow) : c = c' := by
  have get {n x} (u : (s.links ++ [l])[n]? = some x) : s.links[n]? = some x ∨ n = s.links.length ∧ x = l := by
    rcases lt_or_ge n s.links.length with h | h
    · exact .inl (by rwa [List.getElem?_append_left h] at u)
    · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
      exact .inr ⟨by omega, (Option.some.inj u).symm⟩
  rcases get u with u' | ⟨e, rfl⟩ <;> rcases get v with v' | ⟨e', rfl⟩
  exacts [F.places _ _ _ _ u' v' w, (new _ (List.mem_of_getElem? u') w).elim, (new _ (List.mem_of_getElem? v') w.symm).elim, e.trans e'.symm]
theorem inv_waved (i : Inv k g s σ) {e ts msg y} {a : OnlineRun G} (d : Does k g (.sign e ts msg) σ y σ') (ma : (lt σ).runs[e]? = some a)
    (z : wd σ' = wd σ) (tags : (lt σ).tags ⊆ (lt σ').tags) (rest : ∀ e' < (lt σ).runs.length, e' ≠ e → (lt σ').runs[e']? = (lt σ).runs[e']?)
    (here : ∃ a' ∈ (lt σ').runs[e]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.wait = a.wait ∧ a'.log = a.log ∧
      ((∃ p, a'.result = some (some p)) → ∃ p, a.result = some (some p))) : Inv k g s σ' ∧ Grows s σ s σ' := by
  obtain ⟨⟨d1, -⟩, d3⟩ := d
  have n := note_calm (x := .sign e ts msg) (y := y) i.1.calm trivial trivial
  rcases σ' with ⟨⟨⟨w, st⟩, u⟩, μ⟩; obtain rfl : u = σ.1.2 := d1; obtain rfl := d3; obtain rfl : w = wd σ := z
  have h : Grows s σ s (((wd σ, st), σ.1.2), σ.2.note σ.1.1 σ.1.2.1 (.sign e ts msg) y) := { Grows.refl s σ with late := tags }
  refine ⟨⟨i.1.grow h ⟨i.1.calm.1, n⟩, fun l m => ?_⟩, h⟩
  have R := i.2 l m
  by_cases c : l.runBelow = .inr e
  · refine ⟨R.1, ?_⟩; replace R := R.2
    simp only [c, Sum.elim_inr] at R ⊢
    obtain ⟨b, mb, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R
    obtain rfl := Option.some.inj (ma.symm.trans mb)
    obtain ⟨a', ma', e1, e2, e3, e4, e5, e6⟩ := here
    refine ⟨a', ma', e1.trans b1, b2.mono h, e2 ▸ b3.mono h, b4.mono i.1 h b2, b5, e3 ▸ b6, fun p => b7 (e6 p), fun o => ?_⟩
    have := b8 o; unfold WaitsLate at this ⊢; rw [e2, e3, e4, e5]; exact this
  · refine R.mono i.1 h (fun _ _ _ => ⟨rfl, rfl⟩) fun e' he => rest e' ?_ fun v => c (v ▸ he)
    have := R.2; simp only [he, Sum.elim_inr] at this
    obtain ⟨b, mb, -⟩ := this; exact (List.getElem?_eq_some_iff.1 mb).1
theorem short_tries {ts : Bytes} (pw : (ts.tail.map (·.val)).Pairwise (· < ·)) : ts.length < 2 ^ 100 := by
  have := List.Nodup.length_le_of_subset (List.Pairwise.imp (fun h => ne_of_lt h) pw) (l₂ := List.range 256)
    fun x m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact List.mem_range.2 y.2
  simp only [List.length_map, List.length_tail, List.length_range] at this
  exact lt_of_le_of_lt (show ts.length ≤ 257 by omega) (by norm_num)
theorem grows_twin (σ : Mach G) {l' : Link G} (m : l ∈ s.links) (e : stat l' = stat l) (n : l'.n ≠ 0) :
    Grows s σ { s with links := s.links ++ [l'] } σ ∧ origins { s with links := s.links ++ [l'] } ⊆ origins s := by
  have o (x) : x ∈ origins { s with links := s.links ++ [l'] } ↔ x ∈ origins s := by
    simp only [origins, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; rw [back_congr e]; exact List.mem_map_of_mem (f := fun l => stat (back l)) m
  exact ⟨grows_wire σ (fun _ m => m) (fun _ m => m) rfl o fun e' r x m' u v => (List.mem_append.1 m').elim (fun m' => r x m' u v)
    fun m' => absurd (List.mem_singleton.1 m' ▸ v) n, fun x m => (o x).1 m⟩
theorem ok_wavePut (i : Inv k g s σ) (m : l ∈ s.links) {l' : Link G} {b : Message G} {a' : OnlineRun G} {e : ℕ} (st : stat l' = stat l)
    (at' : l'.runBelow = .inr e) (new : ∀ x ∈ s.links, x.runBelow ≠ .inr e) (tr : l'.attempts ≠ 0) (n : passAt l'.task ≤ l'.n ∧ l'.task.slots = 0) (sn : Snap σ l')
    (ag : Agreed σ l') (dig : Digests g s σ l' a'.transcript) (ma : (lt σ).runs[e]? = some a') (seat : a'.party = l'.party) (td : Tidy a'.own.2)
    (kp : a'.result = none) (wl : WaitsLate (wd σ) (putLink l' b) a') (tg : (l'.party, a'.transcript, b.entry) ∈ (lt σ).tags)
    (hp : Brief l') :
    Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ fun _ => Inv k g := by
  have n3 : 3 ≤ passAt l'.task := by unfold passAt; split <;> first | omega | (split_ifs <;> omega)
  obtain ⟨gr, o⟩ := grows_twin σ (l' := putLink l' b) m st (show l'.n ≠ 0 by omega)
  have len : a'.transcript.past.length = l'.n + 1 := by obtain ⟨-, -, nb, ch⟩ := dig; rw [(chain_len ch).1, if_neg tr]
  refine ok_put_sent ?_ ?_ hp <;> simp only [set_last]
  · refine ⟨i.1.grow gr i.1.calm (made := fun x m => .inl (o m)) (places := .inr (places_append i.1 fun x m u => new x m (u.trans at')))
      (brief := .inr (i.1.brief_append hp)),
      fun x m' => (List.mem_append.1 m').elim (rides_same i gr) fun m' => ?_⟩
    obtain rfl := List.mem_singleton.1 m'
    refine ⟨putLink_hears, ?_⟩
    rw [show (putLink l' b).runBelow = .inr e from at']
    exact ⟨a', ma, seat, sn, dig.mono gr, ag, n, td, by simp [kp], fun _ => wl⟩
  · refine .inr ⟨sn, ⟨_, dig.mono gr, fun f hf u => ⟨?_, ?_⟩⟩, fun R mR n u => absurd (octets_at mR n u).1 tr⟩
    · unfold tagsAt; rw [if_neg (by rw [len, dig.1]; omega)]; exact tg
    · obtain ⟨m', f', live, -, -, p3, p4, p5⟩ := wl
      have := p5.1 l'.taken
      rw [p4, if_neg (show ¬ (putLink l' b).attempts = 0 from tr), len] at this
      intro j; rw [show b = m'.body a'.own.2 from p3]
      have := shaped_entry this td hf u j
      cases f <;> exact this
theorem wave_after (fa : Facts) (ok : k.Ok) {σ₁ σ₂ : Mach G} (i : Inv k g s σ₁) (m : l ∈ s.links) {e} (ha : l.runBelow = .inr e)
    {ts msg : Bytes} {y : Response G} (d : Does k g (.sign e (ts.tail.map (·.val)) msg) σ₁ y σ₂) : Inv k g s σ₂ ∧ ∀ b, y = .sent b →
    ∀ σ₃ dg n, n = (lt σ₁).runs.length → Still k g s σ₂ σ₃ → Hashed σ₃ "sign" [l.digest, ts, msg] dg →
    let l' : Link G := { l with runBelow := .inr n, digest := dg, start := l.n, attempts := ts.tail.length, live := 0, picks := [] }
    Ok k g (l'.put s.links.length (.sent b)) { s with links := s.links ++ [l'] } σ₃ fun _ => Inv k g := by
  have R := (i.2 l m).2; simp only [ha, Sum.elim_inr] at R
  obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, b7, -⟩ := R
  have M := b2.here i.1
  obtain ⟨c1, c2, nb, ch⟩ := b3
  have mv : Moves g (.move (.online (.sign e (ts.tail.map (·.val)) msg))) σ₁.1.1 y σ₂.1.1 := d.1.2
  have tok : l.task.Ok ∧ l.task.slots = 0 := ⟨M.1, b5.2⟩
  have seat : l.party ∈ l.task.parties ∪ l.task.receivers := (mem_sdiff.1 M.2).1
  have ready : (∃ p, a.result = some (some p)) → l.task.receivers = ∅ ∧ a.transcript.past.length = l.n ∧ passAt l.task ≤ l.n :=
    fun p => ⟨(b7 p).2.1, by rw [(chain_len ch).1, if_pos (b7 p).1], b5.1⟩
  have lm : ts.tail.length = (ts.tail.map (·.val)).length := (List.length_map _).symm
  have W := fa.wave G g { l with runBelow := .inr (lt σ₁).runs.length, start := l.n, attempts := ts.tail.length, live := 0 } e a
    (ts.tail.map (·.val)) msg σ₁.1.1 y σ₂.1.1 ok.1 tok seat ma b1 c1 b6 ready rfl lm rfl rfl
  obtain ⟨w1, -, w3, w4, w5, w6⟩ := W mv
  obtain ⟨i₂, h₂⟩ := inv_waved i d ma w1 w3 w4 w5
  refine ⟨i₂, ?_⟩
  rintro b rfl σ₃ dg n len r₃ hd l'
  obtain ⟨ne, kp, tg, a', ma', e1, e2, e3, e4, e5⟩ := w6 b rfl
  obtain ⟨t0, nw, -⟩ := b7 kp
  have h₃ := h₂.trans r₃.grows
  have ne' : ts.tail ≠ [] := fun e => ne (by rw [e]; rfl)
  refine (ok_wavePut (l' := l') (a' := a') r₃.inv m rfl rfl (fun x m' u => ?_) (mt List.length_eq_zero_iff.1 ne') b5
    ((b2.mono h₃).imp fun _ ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ => ⟨u1, u2, u3, u4, u5, u6, u7, u8.imp_right fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, rfl⟩⟩)
    (Agreed.mono (l := l) i.1 h₃ b2 b4) ?_ (by unfold lt; rw [r₃.z, len]; exact ma') e1 e3 e4 (WaitsLate.mono r₃.grows e5) (e2 ▸ r₃.grows.late tg)
    (Nat.zero_le _))
  · have := (i.2 x m').2; simp only [u, Sum.elim_inr] at this
    obtain ⟨_, mb, -⟩ := this; exact absurd (List.getElem?_eq_some_iff.1 mb).1 (by rw [len]; exact lt_irrefl _)
  · rw [e2]
    refine ⟨rfl, c2, nb, .wave ts msg ?_ b5.1 nw ne' (short_tries (moves_wave mv)) hd b5.2⟩
    have := ch.mono h₃; rwa [(chain_len ch).2.1 t0, t0] at this
end Act
theorem ok_wave (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (c data) : Ok k g (act k (.sign c data)) s σ fun _ => Inv k g := by
  refine ok_get ?_
  rcases hc : s.links[c]? with _ | l
  · exact ok_fail fun _ => i
  have m := List.mem_of_getElem? hc
  dsimp only
  split
  swap; · exact ok_fail fun _ => i
  rename_i rid ts msg e h
  have ha : l.runBelow = .inr e := (Prod.mk.inj h).2
  refine ok_need i fun _ => ok_then (ok_idle (x := .look) i trivial) ?_
  rintro seen s' σ₁ - ⟨e₀, r₁, -, -, hs⟩; subst s'
  replace i := r₁.inv
  have len : seen.1.length = (lt σ₁).runs.length := by rw [hs, List.length_map, lt, r₁.z]
  refine ok_bind (ok_mono (ok_does _ (by rintro ⟨_, _, ⟨⟩⟩)) ?_)
  rintro y s' σ₂ - ⟨e₀, d⟩; subst s'
  obtain ⟨i₂, next⟩ := wave_after fa ok i m ha d
  rcases y with _ | b | _ | _
  · exact ok_fail fun _ => i₂
  swap; · exact ok_fail fun _ => i₂
  swap; · exact ok_fail fun _ => i₂
  refine ok_then (ok_hash _ _ i₂) ?_
  rintro dg s' σ₃ - ⟨e₀, r₃, -, hd, -⟩; subst s'
  exact ok_set (next b rfl σ₃ dg _ len r₃ hd)
end MoulinMajority.Linking.Keep
