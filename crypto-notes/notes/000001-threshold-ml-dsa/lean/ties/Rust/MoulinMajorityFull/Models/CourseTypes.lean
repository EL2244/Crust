import Rust.MoulinMajorityFull.Types.CoordinatorRelay
/-! # The types Course and Replay of coordinator/channel.rs

Each holds what its run starts from and the answers that it has had. -/
open moulin_majority_full.quorum
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

/-- A run of the coordinator. held lists the findings that its steps have left. -/
structure moulin_majority_full.coordinator.channel.Course where
  (group : alloc.sync.Arc Quorum) (start : Array (Array U8 64#usize) 2#usize) (job : Job)
  (tape : List Inbound := []) (held : List plan.Finding := [])
/-- The coordinator's replay of a party's batch, with the packed dealings that its link gets. -/
structure moulin_majority_full.coordinator.channel.Replay where
  (task : moulin_majority_full.task.Task) (group : alloc.sync.Arc Quorum) («class» place : Usize) (nonce : alloc.vec.Vec U8)
  (seeds : secret.Secret (alloc.vec.Vec U8)) (keys : alloc.vec.Vec U8)
  (deals : Option (alloc.sync.Arc packed.deal.PackedDeals)) (tape : List Got := [])
