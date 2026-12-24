# Cycles and memory of the signer on the Cortex-M4 emulator: python3 device.py [messages]
import os, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '../../shared/hash-tree-device')
import trees

trees.measure(192, int(sys.argv[1]) if sys.argv[1:] else 256)
