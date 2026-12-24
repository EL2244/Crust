import Leaky.Pass
import Leaky.WrapRun
import Leaky.JoinFacts
import Signer.WrapJudge
/-! Key generation and a signing call on a fixed table. -/
namespace MlDsa.Signer.Leaky.S
open Skel Skel.Q Skel.Dist Classical Spec Sd Sd.Fc
open Problems (Y Env Key Rho Mat bytesOf rhoBytes tOf tab)
open Lang (stream)
variable {E : Env} {O h : XQ → Y} {ρ : Rho} {s : Nat → Int} {K : Bytes} {tr : Y}

theorem pass_eq (A : Mat) (s t : Nat → Int) (μ ρ : Bytes) (κ : Nat) : pass A s t μ ρ κ = (mask ρ κ).bind fun y =>
    (hash .shake256 (μ ++ high (Sig.Polys.matVec A (Problems.polysQ y))) 64).bind fun ct => (Fips.sampleInBall ct).bind fun b =>
      let c := Sig.Polys.toq (.ofCoeffs b.1)
      let z := cent fun l => Problems.polysQ y l + c * Problems.polysQ s l
      let r := fun i => Sig.Polys.matVec A (Problems.polysQ y) i - c * Problems.polysQ s (7 + i)
      let ct₀ := fun i => c * Problems.polysQ t i
      let p : Pass := ⟨ct, decide (256 ≤ b.2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
      .ret (p, shows p (high (Sig.Polys.matVec A (Problems.polysQ y))) (failZ 0 z) (failR r)) := rfl
attribute [local irreducible] shows high failZ failR cent hint hintOk unpacked Sig.sibLoop in
theorem pass_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (μ seed : Y) (κ : Nat) {y : Nat → Int}
    (hy : Gives h (mskS seed κ) y) :
    ∃ p, Gives O (pass (E.xa ρ) (unpacked 3 2 (skAt E ρ s K tr) 128) (unpacked 13 4096 (skAt E ρ s K tr) 1568) (bytesOf μ) (bytesOf seed) κ) p ∧
      Same p (loudOf E (keyAt E ρ s) (realView (E.xa ρ) E.chal s { μ := bytesOf μ } y
        (h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y)))))) := by
  have g1 := Orc.gives_mapM (O := O) (List.range 7) fun r _ => T.hash (long_ne seed [(κ + r) % 256, (κ + r) / 256] (List.cons_ne_nil _ _)) 640
  have g1' := Orc.gives_mapM (O := h) (List.range 7) fun r _ =>
    Lang.hash_gives h .shake256 (bytesOf seed ++ [(κ + r) % 256, (κ + r) / 256]) 640
  generalize (List.range 7).map (fun r => stream h .shake256 (bytesOf seed ++ [(κ + r) % 256, (κ + r) / 256]) 640) = v at g1 g1'
  have m : Gives O (mask (bytesOf seed) κ) (unpacked 20 524288 v.flatten 0) := by
    rw [mask_eq, Orc.gives_then g1]; exact gives_ret' rfl
  have m' : Gives h (mask (bytesOf seed) κ) (unpacked 20 524288 v.flatten 0) := by
    rw [mask_eq, Orc.gives_then g1']; exact gives_ret' rfl
  have ey := hy.unique (m'.map cut)
  generalize unpacked 20 524288 v.flatten 0 = y' at m ey
  have e3 : ∀ n < 1792, y' n = y n := fun n hn => by rw [ey]; exact (if_pos hn).symm
  have ew : high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')) = high (commitment (E.xa ρ) { μ := bytesOf μ } y) :=
    high_on fun i _ => by rw [commitment_bare, matVec_on _ fun l hl => polysQ_on (n := 7) e3 hl]
  have g2 := Orc.gives_cut O (bytesOf μ ++ high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')))
  rw [T.H _ _ (long_ne _ _ (high_ne _))] at g2
  have e0 : h (.shake256, bytesOf μ ++ high (Sig.Polys.matVec (E.xa ρ) (Problems.polysQ y')), 0) =
      h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y))) := by rw [ew]; rfl
  rw [e0] at g2
  generalize h (hpt (bytesOf μ ++ high (commitment (E.xa ρ) { μ := bytesOf μ } y))) = Y at g2 ⊢
  have g3 := T.sb (Problems.cutC Y)
  have ec : E.chal Y = .ofCoeffs (Sig.sibLoop (fun t => ((bytesOf (E.sb (Problems.cutC Y))).getD (t / 8) 0).testBit (t % 8))
      ((bytesOf (E.sb (Problems.cutC Y))).drop 8) 196 fun _ => 0).1 := by
    rw [Env.chal, take_cut, Env.sib, Orc.bytes_decode]; rfl
  rw [← take_cut] at g3
  have l0 : (rhoBytes ρ ++ K ++ bytesOf tr).length = 128 := by
    rw [List.length_append, List.length_append, Orc.rhoBytes_len, hK, Problems.PF.bytesOf_length]
  have e1 : ∀ n < 3840, unpacked 3 2 (skAt E ρ s K tr) 128 n = s n := fun n hn => by
    have := hs n hn
    unfold skAt skOf
    rw [List.append_assoc]
    exact unpacked_packed 3 2 s l0 _ hn (by omega) (by omega)
  have e2 : ∀ n < 2048, unpacked 13 4096 (skAt E ρ s K tr) 1568 n = t0f (keyAt E ρ s) n := fun n hn => by
    have sp := Rounding.power2Round_spec (flat (Problems.abar (E.xa ρ) (Problems.polysQ s)) n)
    have a := unpacked_packed 13 4096 (n := 8) (o := 1568) (fun n => (Rounding.power2Round (flat (Problems.abar (E.xa ρ) (Problems.polysQ s)) n)).2)
      (pre := rhoBytes ρ ++ K ++ bytesOf tr ++ packed 3 2 15 s) (by rw [List.length_append, l0, length_packed]) [] hn
      (by omega) (by omega)
    rw [List.append_nil] at a
    exact Eq.trans a (congrArg (fun x : Int => (Rounding.power2Round x).2) (t_at E ρ s hn))
  have c := pass_core (E := E) (ρ := ρ) e1 e2 e3 (bytesOf μ) Y
  refine ⟨_, ?_, c⟩
  rw [pass_eq, Orc.gives_then m, Orc.gives_then g2, Orc.gives_then g3, ← ec]
  exact gives_ret' rfl
def Alike (l l' : List (Pass × Events)) : Prop :=
  l.flatMap (·.2) = l'.flatMap (·.2) ∧ l.getLast?.map (·.1.sig) = l'.getLast?.map (·.1.sig)
theorem Alike.events {l l' : List (Pass × Events)} (h : Alike l l') : events l = events l' := by
  have e : ∀ o : Option (Pass × Events), o.elim [] (·.1.sig) = (o.map (·.1.sig)).getD [] := fun o => by cases o <;> rfl
  unfold Leaky.events
  rw [h.1, e, e, h.2]
theorem Alike.cons {p p' : Pass × Events} (e : Same p p') {l l' : List (Pass × Events)} (h : Alike l l') : Alike (p :: l) (p' :: l') := by
  refine ⟨by rw [List.flatMap_cons, List.flatMap_cons, e.shown, h.1], ?_⟩
  have := h.2
  rw [List.getLast?_cons, List.getLast?_cons, Option.map_some, Option.map_some]
  cases a : l.getLast? <;> cases b : l'.getLast? <;> rw [a, b] at this
  · exact congrArg some e.sig
  · cases this
  · cases this
  · exact this
theorem upTo_gives {α : Type} {f : Nat → Orc (Pass × Events)} {g : α → Pass × Events} {v : Nat → α}
    (h : ∀ κ, ∃ p, Gives O (f κ) p ∧ Same p (g (v κ))) :
    ∀ n κ, ∃ l, Gives O (upTo (·.1.stops) f n κ) l ∧ Alike l ((runTo (fun a => (g a).1.stops) v n κ).map g)
  | 0, _ => ⟨[], rfl, rfl, rfl⟩
  | n + 1, κ => by
    obtain ⟨p, hp, e⟩ := h κ
    obtain ⟨l, hl, a⟩ := upTo_gives h n (κ + 7)
    unfold upTo runTo
    by_cases c : p.1.stops = true
    · refine ⟨[p], hp.bind (by rw [if_pos c]; rfl), ?_⟩
      rw [if_pos (e.stops ▸ c)]
      exact Alike.cons e ⟨rfl, rfl⟩
    · refine ⟨p :: l, hp.bind (by rw [if_neg c]; exact hl.map _), ?_⟩
      rw [if_neg (e.stops ▸ c)]
      exact a.cons e

attribute [local irreducible] upTo runTo
theorem signMu_eq (sk μ rnd : Bytes) : signMu sk μ rnd = (Fips.expandA (sk.take 32)).bind fun A =>
    if Short A then .ret [.reply [] []] else (hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64).bind fun ρ =>
      (upTo (·.1.stops) (pass (Fips.matrix A) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ ρ) 1024 0).bind fun l =>
        .ret (events l) := rfl
attribute [local irreducible] pass loudOf skAt realView high in
theorem pass_at (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (μ seed : Y) (κ : Nat) :
    ∃ p, Gives O (pass (E.xa ρ) (unpacked 3 2 (skAt E ρ s K tr) 128) (unpacked 13 4096 (skAt E ρ s K tr) 1568) (bytesOf μ) (bytesOf seed) κ) p ∧
      Same p (loudOf E (keyAt E ρ s) (viewAt E h ρ s μ seed κ)) := by
  unfold viewAt
  exact pass_gives T hs hK μ seed κ (maskAt_gives h seed κ)
theorem views_eq (p : Nm) : viewsAt E h ρ s K p =
    runTo (fun v => (loudOf E (keyAt E ρ s) v).1.stops) (viewAt E h ρ s p.2 (h (hpt (K ++ p.enc)))) 1024 0 := rfl
attribute [local irreducible] pass loudOf viewAt viewsAt skAt events Fips.expandA hash in
theorem signMu_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (rnd : Seed) (μ : Y) :
    Gives O (signMu (skAt E ρ s K tr) (bytesOf μ) (bytesOf rnd)) (events ((viewsAt E h ρ s K (rnd, μ)).map (loudOf E (keyAt E ρ s)))) := by
  obtain ⟨a, b, -⟩ := sk_parts (E := E) (ρ := ρ) (s := s) (tr := tr) hK
  obtain ⟨l, hl, e⟩ := upTo_gives (O := O) (g := loudOf E (keyAt E ρ s)) (v := viewAt E h ρ s μ (h (hpt (K ++ Nm.enc (rnd, μ)))))
    (pass_at (tr := tr) T hs hK μ _) 1024 0
  rw [signMu_eq, a, b, views_eq, ← e.events]
  refine Gives.bind (T.xa ρ) ?_
  rw [if_neg (not_short _), T.mat]
  refine Gives.bind (Orc.gives_64 O _) ?_
  rw [seed_point T hK]
  exact Gives.bind hl (Eq.refl _)
attribute [local irreducible] signMu events viewsAt loudOf skAt hash in
theorem sign_gives (T : Tab E O h) (hs : Problems.Short s) (hK : K.length = 32) (ext : Bool) (rnd : Seed) (m : Bytes) (μ : Y)
    (e : muOf h tr ext m = bytesOf μ) (hm : ext = false → m ≠ []) : Gives O (sign ext (skAt E ρ s K tr) m (bytesOf rnd))
      (events ((viewsAt E h ρ s K (rnd, μ)).map (loudOf E (keyAt E ρ s)))) := by
  have := signMu_gives (ρ := ρ) (tr := tr) T hs hK rnd μ
  unfold sign
  cases ext with
  | true =>
    obtain rfl : m = bytesOf μ := e
    rw [if_pos rfl, if_pos (Problems.PF.bytesOf_length μ)]
    exact this
  | false =>
    rw [if_neg Bool.false_ne_true, if_neg (hm rfl), (sk_parts hK).2.2]
    refine (Orc.gives_64 O _).bind ?_
    rw [T.H _ _ (length_bytes _ _ (hm rfl))]
    exact (show bytesOf μ = bytesOf (h (.shake256, bytesOf tr ++ m, 0)) from e.symm) ▸ this
attribute [local irreducible] shows passOf in
theorem reply_events (k : Key) (l : List View) :
    (reply (events (l.map (loudOf E k)))).1 = (l.map (passOf E k)).getLast?.elim [] (·.sig) := by
  obtain ⟨r, e⟩ := J.events_told (l := l.map (loudOf E k)) fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact J.shows_reveals ..
  rw [e, reply_reveals, List.getLast?_map, List.getLast?_map]
  cases l.getLast? <;> rfl
theorem reply_last (a b : Bytes) : reply [.reply a b] = (a, b) := rfl
theorem reply_two (x : List Nat) (a b : Bytes) : reply [.reveal x, .reply a b] = (a, b) := rfl
theorem sk_low (hK : K.length = 32) : (skAt E ρ s K tr).drop 1568 = low (keyAt E ρ s) := by
  unfold skAt skOf low
  rw [List.drop_left' (by simp only [List.length_append, Orc.rhoBytes_len, hK, Problems.PF.bytesOf_length, length_packed])]
  exact packed_on 13 4096 8 fun n hn => congrArg (fun x : Int => (Rounding.power2Round x).2) (t_at E ρ s hn)
attribute [local irreducible] Spec.keygen skAt low pattern Problems.Key.pk reply in
theorem keygen_gives (T : Tab E O h) {ξ : Bytes} (hξ : ξ.length = 32) {ss : List Bytes} (e : Gives h (seedsOf ξ) (ρ, K, ss)) :
    K.length = 32 ∧ Gives O (keygen ξ) (.reveal (if Short (ss.map Fips.halves) then [] else low (keyAt E ρ (secret ss))) ::
      ((.reveal (rhoBytes ρ) :: ss.map fun s => .reveal (pattern s)) ++ if Short (ss.map Fips.halves) then [.reply [] []] else
        [.reveal ((keyAt E ρ (secret ss)).pk.drop 32),
          .reply (keyAt E ρ (secret ss)).pk (skAt E ρ (secret ss) K (h (hpt (keyAt E ρ (secret ss)).pk)))])) := by
  obtain ⟨hK, g⟩ := Sd.keygen_gives T hξ e
  refine ⟨hK, ?_⟩
  have r := fun l' => reply_reveals (rhoBytes ρ :: ss.map pattern) l'
  simp only [List.map_cons, List.map_map] at r
  unfold keygen
  refine cast (congrArg (Gives O _) ?_) (g.map fun l => (.reveal ((reply l).2.drop 1568) :: l : Events))
  refine congrArg (Ev.reveal · :: _) ?_
  refine (congrArg (fun x : Bytes × Bytes => x.2.drop 1568) (r _)).trans ?_
  by_cases c : Short (ss.map Fips.halves)
  · rw [if_pos c, if_pos c, reply_last [] []]; rfl
  · rw [if_neg c, if_neg c, reply_two]; exact sk_low hK
end MlDsa.Signer.Leaky.S
